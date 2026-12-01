include "../Problems/SetCover.dfy"
include "Relabeling.dfy"

/*
Costed relabeling from `SetCoverSetInstance<T>` (compound `set<T>` labels)
to `SetSystemInstance<nat>` (atomic `nat` labels with `DefaultUniverse()`).
Connects `TransformHittingSetToSetCover` directly to `VerifySetCover` and
`TransformSetCoverToCDPC`.
*/

method RelabelSetCover<T(!new)>(
    instance:SetCoverSetInstance<T>, ghost weight:T -> nat, ghost counter_in:nat := 0)
    returns (r:SetSystemInstance<nat>, ghost counter:nat)
  // Representation in
  requires instance.universe.Valid() && instance.sets.Valid()
  // State in
  requires SetCoverValidInstance(instance.Model())
  // Representation out
  ensures r.universe.DefaultUniverse() && r.sets.DefaultUniverse()
  ensures r.Size(NatBits) <= BudgetRelabelSetSystemOutputSize(instance.Size(weight))
  ensures IsPolynomial(BudgetRelabelSetSystemOutputSize)
  // State out
  ensures SetCoverValidInstance(r.Model())
  ensures SetCover(instance.Model()) <==> SetCover(r.Model())
  // Cost
  ensures counter_in < counter <= counter_in + BudgetRelabelSetSystem(instance.Size(weight))
  ensures IsPolynomial(BudgetRelabelSetSystem)
{
  ghost var labels:map<set<T>, nat>;
  r, labels, counter := RelabelSetSystem(instance, weight, counter_in);
  set_cover_relabel_equivalence(instance.Model(), labels);
  assert IsPolynomial(BudgetRelabelSetSystem) && IsPolynomial(BudgetRelabelSetSystemOutputSize) by {
    relabel_set_system_is_polynomial();
  }
}
