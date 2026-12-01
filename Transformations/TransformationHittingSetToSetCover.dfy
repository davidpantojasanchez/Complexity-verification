include "../Budgets/BudgetsSetCover.dfy"
include "../Problems/SetSystemRepresentation.dfy"
include "../Problems/HittingSet.dfy"
include "../Problems/SetCover.dfy"
include "../Reductions/ReductionHittingSetToSetCover.dfy"
include "BuildSetSystemIncidence.dfy"
include "../Arithmetic/BitLengths.dfy"
include "../Foundations/CollectionLaws.dfy"
include "../Foundations/LoopCosts.dfy"
include "../Collections/ConcreteSet.dfy"

/*
Relative NP-hardness of Set Cover via polynomial-time many-one reduction from
Hitting Set (assumed externally to be NP-hard) in the weighted counter model:
(1) Answer equivalence and validity preservation (from ReductionHittingSetToSetCover.dfy).
(2) Polynomial transformation cost (with IsPolynomial from BudgetsSetCover.dfy).
(3) Polynomial output size (with IsPolynomial from BudgetsSetCover.dfy).
TransformHittingSetToSetCover combines all three guarantees in its public contract.
*/

// Transformation method that implements the mathematical reduction defined in ReductionHittingSetToSetCover.dfy.
method {:isolate_assertions} TransformHittingSetToSetCover<T(!new)>(
    instance:SetSystemInstance<T>, ghost weight:T -> nat, ghost counter_in:nat := 0)
    returns (r:SetCoverSetInstance<T>, ghost counter:nat)
  // Representation in
  requires instance.universe.DefaultUniverse() && instance.sets.DefaultUniverse()
  // State in
  requires HittingSetValidInstance(instance.Model())
  // Representation out
  ensures r.universe.Valid() && r.sets.Valid()
  ensures r.Size(weight) <= BudgetHittingSetToSetCoverOutputSize(instance.Size(weight))
  ensures IsPolynomial(BudgetHittingSetToSetCoverOutputSize)
  // State out
  ensures r.Model() == HittingSetToSetCover(instance.Model())
  ensures SetCoverValidInstance(r.Model())
  ensures HittingSet(instance.Model()) <==> SetCover(r.Model())
  // Cost
  ensures counter_in < counter <= counter_in + BudgetTransformHittingSetToSetCover(instance.Size(weight))
  ensures IsPolynomial(BudgetTransformHittingSetToSetCover)
{
  var U, S, k := instance.universe, instance.sets, instance.k;
  transform_hs_sc_input_bound(instance, weight);
  ghost var n := instance.SizeBound(weight);
  ghost var size := IncidenceConstructionSizeBound(n);
  ghost var primitiveBudget := BudgetOperation(size);
  ghost var context := SetContext(weight, size);
  var emptySet:Set<T>;
  emptySet, counter := NewSet(counter_in);
  assert counter <= counter_in + primitiveBudget;
  var containsEmpty:bool;
  containsEmpty, counter := S.Contains(emptySet, counter, context);
  assert counter <= counter_in + 2*primitiveBudget;
  // An empty source member makes the Hitting Set instance negative.
  var coverSets:SetSetSet<T>;
  if containsEmpty {
    ghost var coverUniverse := (set s | s in S.Model() :: {s});
    coverSets, counter := NewSetSetSet(counter, universe := coverUniverse);
    assert |coverUniverse| == S.Cardinality() by {
      var singleton := (s:set<T>) => {s};
      assert coverUniverse == Image_set(S.Model(), singleton);
      injective_image_cardinality_set(S.Model(), singleton);
    }
    incidence_family_size_bound(S, coverSets, weight, n);
    var remainingS:SetSet<T> := S;
    var remainingSEmpty:bool;
    remainingSEmpty, counter := remainingS.IsEmpty(counter, context);

    ghost var loopBase := counter_in + 4*primitiveBudget;
    linear_loop_budget_zero(loopBase, BudgetAddSingletonSourceSet(size));
    while (!remainingSEmpty)
      // Progress
      decreases remainingS.Cardinality()
      invariant remainingSEmpty == (remainingS.Model() == {})
      // Representation
      invariant coverSets.USizeBound(weight) <= size
      invariant coverSets.Valid()
      invariant remainingS.Within(S)
      // State
      invariant coverSets.Universe() == coverUniverse
      invariant coverSets.Model() == (set s | s in (S.Model() - remainingS.Model()) :: {s})
      // Cost
      invariant counter_in < counter
      invariant counter <= LinearLoopBudget(loopBase, BudgetAddSingletonSourceSet(size), S.Cardinality() - remainingS.Cardinality())
    {
      linear_loop_budget_step(loopBase, BudgetAddSingletonSourceSet(size), S.Cardinality() - remainingS.Cardinality());
      remainingS, coverSets, remainingSEmpty, counter := AddSingletonSourceSet(S, remainingS, coverSets, weight, counter, size);
    }

    linear_loop_budget_bound(loopBase, BudgetAddSingletonSourceSet(size), S.Cardinality() - remainingS.Cardinality(), n);
    assert coverSets.Model() == (set s | s in S.Model() :: {s});
    nat_bits_monotonic(0, k);
    r := SetSystemSetInstance(S, coverSets, 0);
  } else {
    coverSets, counter := BuildIncidenceFamily(U, S, weight, counter, n);
    r := SetSystemSetInstance(S, coverSets, k);
  }

  transform_hs_sc_output_size_bound(instance, r, weight);
  assert counter_in < counter <= counter_in + BudgetTransformHittingSetToSetCover(instance.Size(weight));
  hitting_set_to_set_cover(instance.Model());
  assert IsPolynomial(BudgetTransformHittingSetToSetCover) by {
    transform_hs_sc_is_polynomial();
  }
  assert IsPolynomial(BudgetHittingSetToSetCoverOutputSize) by {
    hs_sc_output_size_is_polynomial();
  }
}


method AddSingletonSourceSet<T>(S:SetSet<T>, remainingS:SetSet<T>, coverSets:SetSetSet<T>,
    ghost weight:T -> nat, ghost counter_in:nat, ghost size:nat)
    returns (remainingSOut:SetSet<T>, coverSetsOut:SetSetSet<T>, remainingSEmpty:bool, ghost counter:nat)
  // Progress in
  requires remainingS.Model() != {}
  // Representation in
  requires S.SizeBound(weight) <= size
  requires coverSets.USizeBound(weight) <= size
  requires coverSets.Valid()
  requires coverSets.Universe() == (set s | s in S.Model() :: {s})
  requires remainingS.Within(S)
  // State in
  requires coverSets.Model() == (set s | s in (S.Model() - remainingS.Model()) :: {s})
  // Progress out
  ensures remainingSEmpty == (remainingSOut.Model() == {})
  ensures remainingSOut.Cardinality() == remainingS.Cardinality() - 1
  // Representation out
  ensures coverSetsOut.Valid()
  ensures coverSetsOut.Universe() == coverSets.Universe()
  ensures coverSetsOut.USizeBound(weight) == coverSets.USizeBound(weight)
  ensures remainingSOut.Within(S)
  // State out
  ensures coverSetsOut.Model() == (set s | s in (S.Model() - remainingSOut.Model()) :: {s})
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetAddSingletonSourceSet(size)
{
  ghost var context := SetContext(weight, size);
  remainingS.within_bound(S, context);
  var member:Set<T>; member, counter := remainingS.Pick(counter_in, context);
  remainingSOut, counter := remainingS.Remove(member, counter, context);
  var singletonSet:SetSet<T>; singletonSet, counter := NewSetSet(counter, universe := S.Model());
  reveal singletonSet.UCardinality1();
  singletonSet, counter := singletonSet.Add(member, counter, context);
  singletonSet.within_bound(S, context);
  coverSetsOut, counter := coverSets.Add(singletonSet, counter, context);
  reveal coverSetsOut.UCardinality1(), coverSetsOut.UCardinality2(), coverSets.UCardinality1(), coverSets.UCardinality2();
  remainingSEmpty, counter := remainingSOut.IsEmpty(counter, context);
}
