include "../Problems/HittingSet.dfy"
include "Relabeling.dfy"

// Assign atomic natural labels to the universe and each member of the family.
method RelabelHittingSet<T(!new)>(
    instance:HittingSetSetInstance<T>, ghost weight:T -> nat, ghost counter_in:nat := 0)
    returns (r:SetSystemInstance<nat>, ghost counter:nat)
  // Representation in
  requires instance.universe.Valid() && instance.sets.Valid()
  // State in
  requires HittingSetValidInstance(instance.Model())
  // Representation out
  ensures r.universe.DefaultUniverse() && r.sets.DefaultUniverse()
  ensures r.Size(NatBits) <= BudgetRelabelSetSystemOutputSize(instance.Size(weight))
  ensures IsPolynomial(BudgetRelabelSetSystemOutputSize)
  // State out
  ensures HittingSetValidInstance(r.Model())
  ensures HittingSet(instance.Model()) <==> HittingSet(r.Model())
  // Cost
  ensures counter_in < counter <= counter_in + BudgetRelabelSetSystem(instance.Size(weight))
  ensures IsPolynomial(BudgetRelabelSetSystem)
{
  ghost var labels:map<set<T>, nat>;
  r, labels, counter := RelabelSetSystem(instance, weight, counter_in);
  hitting_set_relabel_equivalence(instance.Model(), labels);
  assert IsPolynomial(BudgetRelabelSetSystem) && IsPolynomial(BudgetRelabelSetSystemOutputSize) by {
    relabel_set_system_is_polynomial();
  }
}
