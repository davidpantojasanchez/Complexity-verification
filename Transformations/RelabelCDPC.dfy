include "../Budgets/BudgetsCDPC.dfy"
include "../Problems/CDPCRepresentation.dfy"
include "../Problems/CDPCLemmas.dfy"
include "Relabeling.dfy"

/*
Costed relabeling from `CDPCSetInstance<T>` (compound `set<T>` labels)
to `CDPCInstance<nat>` (atomic `nat` labels with `DefaultUniverse()`).
Connects `TransformSetCoverToCDPC` directly to `VerifyCDPC` and
`CDPCHasShortCertificate`.
*/

method RelabelCDPC<T(!new)>(
    instance:CDPCSetInstance<T>, ghost weight:T -> nat, ghost counter_in:nat := 0)
    returns (r:CDPCInstance<nat>, ghost counter:nat)
  // Representation in
  requires instance.questions.Valid() && instance.fitness.Valid() &&
    instance.multiplicity.Valid() && instance.privateQuestions.Valid()
  // State in
  requires CDPCValidInstance(instance.Model())
  // Representation out
  ensures r.questions.DefaultUniverse() && r.fitness.DefaultUniverse() &&
    r.multiplicity.DefaultUniverse() && r.privateQuestions.DefaultUniverse()
  ensures r.Size(NatBits) <= BudgetRelabelCDPCOutputSize(instance.Size(weight))
  ensures IsPolynomial(BudgetRelabelCDPCOutputSize)
  // State out
  ensures CDPCValidInstance(r.Model())
  ensures CDPC(instance.Model()) <==> CDPC(r.Model())
  // Cost
  ensures counter_in < counter <= counter_in + BudgetRelabelCDPC(instance.Size(weight))
  ensures IsPolynomial(BudgetRelabelCDPC)
{
  ghost var n := instance.SizeBound(weight);
  var ids:Map_Set_T<T, nat>;
  ids, counter := NumberSets(instance.questions, weight, n, counter_in);
  var questionsOut:Set<nat>;
  questionsOut, counter := RelabelSetSet(instance.questions, ids, weight, n, counter);
  var privateOut:Set<nat>;
  privateOut, counter := RelabelSetSet(instance.privateQuestions, ids, weight, n, counter);
  var fitnessOut:Map_Map_T<nat, bool, bool>;
  fitnessOut, counter := RelabelCandidateTable(instance.fitness, ids, weight, BoolBits, n, counter);
  var multiplicityOut:Map_Map_T<nat, bool, nat>;
  multiplicityOut, counter := RelabelCandidateTable(instance.multiplicity, ids, weight, NatBits, n, counter);
  r := CDPCInstance(questionsOut, fitnessOut, multiplicityOut, privateOut, instance.thresholds);
  relabel_cdpc_input_bound(instance, weight);
  assert counter_in < counter <= counter_in + BudgetRelabelCDPC(instance.Size(weight));
  relabel_cdpc_output_size_bound(instance, r, weight);
  assert r.Model() == RelabelCDPCModel(instance.Model(), ids.Model());
  cdpc_relabel_equivalence(instance.Model(), ids.Model());
  assert IsPolynomial(BudgetRelabelCDPC) by {
    relabel_cdpc_is_polynomial();
  }
  assert IsPolynomial(BudgetRelabelCDPCOutputSize) by {
    relabel_cdpc_output_size_is_polynomial();
  }
}
