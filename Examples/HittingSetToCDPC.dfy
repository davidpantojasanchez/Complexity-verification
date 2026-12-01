include "../Reductions/ReductionHittingSetToSetCover.dfy"
include "../Reductions/ReductionSetCoverToCDPC.dfy"
include "../Transformations/TransformationHittingSetToSetCover.dfy"
include "../Transformations/RelabelSetCover.dfy"
include "../Transformations/TransformationSetCoverToCDPC.dfy"
include "../Transformations/RelabelCDPC.dfy"

/*
End-to-end chaining of Hitting Set -> Set Cover -> binary CDPC:
1. Ghost model-level reduction (`HittingSetToCDPC`, `hitting_set_to_cdpc`).
2. Executable polynomial-time transformation (`TransformHittingSetToCDPC`),
   composing both transformations with costed relabeling so the output
   is an atomic-label `CDPCInstance<nat>` ready for `VerifyCDPC`.
*/

// Model-level reduction chain

ghost function HittingSetToCDPC<T(!new)>(instance:HittingSetModel<T>): (r:CDPCModel<set<set<T>>>)
  requires HittingSetValidInstance(instance)
  ensures CDPCValidInstance(r)
{
  SetCoverToCDPC(HittingSetToSetCover(instance))
}

lemma hitting_set_to_cdpc<T(!new)>(instance:HittingSetModel<T>)
  requires HittingSetValidInstance(instance)
  ensures CDPCValidInstance(HittingSetToCDPC(instance))
  ensures HittingSet(instance) <==> CDPC(HittingSetToCDPC(instance))
{
  hitting_set_to_set_cover(instance);
  set_cover_to_cdpc(HittingSetToSetCover(instance));
}

// Executable end-to-end polynomial-time reduction Hitting Set -> binary CDPC.
method TransformHittingSetToCDPC<T(!new)>(
    instance:SetSystemInstance<T>, ghost weight:T -> nat, ghost counter_in:nat := 0)
    returns (r:CDPCInstance<nat>, ghost counter:nat)
  // Representation in
  requires instance.universe.DefaultUniverse() && instance.sets.DefaultUniverse()
  // State in
  requires HittingSetValidInstance(instance.Model())
  // Representation out
  ensures r.questions.DefaultUniverse() && r.fitness.DefaultUniverse() &&
    r.multiplicity.DefaultUniverse() && r.privateQuestions.DefaultUniverse()
  ensures r.Size(NatBits) <= BudgetHittingSetToCDPCOutputSize(instance.Size(weight))
  ensures IsPolynomial(BudgetHittingSetToCDPCOutputSize)
  // State out
  ensures CDPCValidInstance(r.Model())
  ensures HittingSet(instance.Model()) <==> CDPC(r.Model())
  // Cost
  ensures counter_in < counter <= counter_in + BudgetTransformHittingSetToCDPC(instance.Size(weight))
  ensures IsPolynomial(BudgetTransformHittingSetToCDPC)
{
  var scSet:SetCoverSetInstance<T>;
  scSet, counter := TransformHittingSetToSetCover(instance, weight, counter_in);
  var scAtomic:SetSystemInstance<nat>;
  scAtomic, counter := RelabelSetCover(scSet, weight, counter);
  var cdpcSet:CDPCSetInstance<nat>;
  cdpcSet, counter := TransformSetCoverToCDPC(scAtomic, NatBits, counter);
  r, counter := RelabelCDPC(cdpcSet, NatBits, counter);
  hitting_set_to_cdpc_stage_bounds(
    instance.Size(weight), scSet.Size(weight), scAtomic.Size(NatBits), cdpcSet.Size(NatBits), r.Size(NatBits));
}

// Executable transformation chain budgets

// Stage size envelopes in source Hitting Set instance size `n`.
ghost function BudgetHittingSetToAtomicSetCoverSize(n:nat):nat
{
  BudgetRelabelSetSystemOutputSize(BudgetHittingSetToSetCoverOutputSize(n))
}

ghost function BudgetHittingSetToCDPCSetSize(n:nat):nat
{
  BudgetSetCoverToCDPCOutputSize(BudgetHittingSetToAtomicSetCoverSize(n))
}

ghost function BudgetHittingSetToCDPCOutputSize(n:nat):nat
{
  BudgetRelabelCDPCOutputSize(BudgetHittingSetToCDPCSetSize(n))
}

ghost function BudgetTransformHittingSetToCDPC(n:nat):nat
{
  BudgetTransformHittingSetToSetCover(n) +
    BudgetRelabelSetSystem(BudgetHittingSetToSetCoverOutputSize(n)) +
    BudgetTransformSetCoverToCDPC(BudgetHittingSetToAtomicSetCoverSize(n)) +
    BudgetRelabelCDPC(BudgetHittingSetToCDPCSetSize(n))
}

// Supporting budget lemmas

lemma hitting_set_to_cdpc_stage_bounds(L:nat, s1:nat, s2:nat, s3:nat, s4:nat)
  requires s1 <= BudgetHittingSetToSetCoverOutputSize(L)
  requires s2 <= BudgetRelabelSetSystemOutputSize(s1)
  requires s3 <= BudgetSetCoverToCDPCOutputSize(s2)
  requires s4 <= BudgetRelabelCDPCOutputSize(s3)
  ensures IsPolynomial(BudgetHittingSetToCDPCOutputSize)
  ensures IsPolynomial(BudgetTransformHittingSetToCDPC)
  ensures s4 <= BudgetHittingSetToCDPCOutputSize(L)
  ensures BudgetRelabelSetSystem(s1) <= BudgetRelabelSetSystem(BudgetHittingSetToSetCoverOutputSize(L))
  ensures BudgetTransformSetCoverToCDPC(s2) <= BudgetTransformSetCoverToCDPC(BudgetHittingSetToAtomicSetCoverSize(L))
  ensures BudgetRelabelCDPC(s3) <= BudgetRelabelCDPC(BudgetHittingSetToCDPCSetSize(L))
{
  transform_hs_sc_is_polynomial();
  hs_sc_output_size_is_polynomial();
  relabel_set_system_is_polynomial();
  transform_sc_cdpc_is_polynomial();
  sc_cdpc_output_size_is_polynomial();
  relabel_cdpc_is_polynomial();
  relabel_cdpc_output_size_is_polynomial();

  monotonic_apply(BudgetRelabelSetSystem, s1, BudgetHittingSetToSetCoverOutputSize(L));
  monotonic_apply(BudgetRelabelSetSystemOutputSize, s1, BudgetHittingSetToSetCoverOutputSize(L));
  monotonic_apply(BudgetTransformSetCoverToCDPC, s2, BudgetHittingSetToAtomicSetCoverSize(L));
  monotonic_apply(BudgetSetCoverToCDPCOutputSize, s2, BudgetHittingSetToAtomicSetCoverSize(L));
  monotonic_apply(BudgetRelabelCDPC, s3, BudgetHittingSetToCDPCSetSize(L));
  monotonic_apply(BudgetRelabelCDPCOutputSize, s3, BudgetHittingSetToCDPCSetSize(L));

  compose_polynomial_monotonic(
    BudgetHittingSetToAtomicSetCoverSize, BudgetRelabelSetSystemOutputSize, BudgetHittingSetToSetCoverOutputSize);
  compose_polynomial_monotonic(
    BudgetHittingSetToCDPCSetSize, BudgetSetCoverToCDPCOutputSize, BudgetHittingSetToAtomicSetCoverSize);
  compose_polynomial_monotonic(
    BudgetHittingSetToCDPCOutputSize, BudgetRelabelCDPCOutputSize, BudgetHittingSetToCDPCSetSize);

  var c1 := (n:nat) => BudgetRelabelSetSystem(BudgetHittingSetToSetCoverOutputSize(n));
  var c2 := (n:nat) => BudgetTransformSetCoverToCDPC(BudgetHittingSetToAtomicSetCoverSize(n));
  var c3 := (n:nat) => BudgetRelabelCDPC(BudgetHittingSetToCDPCSetSize(n));
  compose_polynomial_monotonic(c1, BudgetRelabelSetSystem, BudgetHittingSetToSetCoverOutputSize);
  compose_polynomial_monotonic(c2, BudgetTransformSetCoverToCDPC, BudgetHittingSetToAtomicSetCoverSize);
  compose_polynomial_monotonic(c3, BudgetRelabelCDPC, BudgetHittingSetToCDPCSetSize);
  var firstPair := (n:nat) => BudgetTransformHittingSetToSetCover(n) + c1(n);
  var lastPair := (n:nat) => c2(n) + c3(n);
  sum_polynomial_monotonic(firstPair, BudgetTransformHittingSetToSetCover, c1);
  sum_polynomial_monotonic(lastPair, c2, c3);
  sum_polynomial_monotonic(BudgetTransformHittingSetToCDPC, firstPair, lastPair);
}
