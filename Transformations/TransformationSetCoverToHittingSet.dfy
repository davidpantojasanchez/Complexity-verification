include "../Budgets/BudgetsHittingSet.dfy"
include "../Reductions/ReductionSetCoverToHittingSet.dfy"
include "../Problems/SetSystemRepresentation.dfy"
include "BuildSetSystemIncidence.dfy"

/*
Relative NP-hardness of Hitting Set via polynomial-time many-one reduction from
Set Cover in the weighted counter model:
(1) Answer equivalence and validity preservation (from ReductionSetCoverToHittingSet.dfy).
(2) Polynomial transformation cost (with IsPolynomial from BudgetsHittingSet.dfy).
(3) Polynomial output size (with IsPolynomial from BudgetsHittingSet.dfy).
TransformSetCoverToHittingSet combines all three guarantees in its public contract.
*/

// Each target element is a source member, and each target member is an incidence set.
method TransformSetCoverToHittingSet<T>(
    instance:SetSystemInstance<T>, ghost weight:T -> nat, ghost counter_in:nat := 0)
    returns (r:HittingSetSetInstance<T>, ghost counter:nat)
  // Representation in
  requires instance.universe.DefaultUniverse() && instance.sets.DefaultUniverse()
  // State in
  requires SetCoverValidInstance(instance.Model())
  // Representation out
  ensures r.universe.Valid() && r.sets.Valid()
  ensures r.Size(weight) <= BudgetSetCoverToHittingSetOutputSize(instance.Size(weight))
  ensures IsPolynomial(BudgetSetCoverToHittingSetOutputSize)
  // State out
  ensures r.Model() == SetCoverToHittingSet(instance.Model())
  ensures HittingSetValidInstance(r.Model())
  ensures SetCover(instance.Model()) <==> HittingSet(r.Model())
  // Cost
  ensures counter_in < counter <= counter_in + BudgetTransformSetCoverToHittingSet(instance.Size(weight))
  ensures IsPolynomial(BudgetTransformSetCoverToHittingSet)
{
  var U, S, k := instance.universe, instance.sets, instance.k;
  var family:SetSetSet<T>;
  family, counter := BuildIncidenceFamily(U, S, weight, counter_in, instance.SizeBound(weight));
  r := SetSystemSetInstance(S, family, k);

  transform_sc_hs_input_bound(instance, weight);
  transform_sc_hs_output_size_bound(instance, r, weight);
  set_cover_to_hitting_set(instance.Model());
  assert IsPolynomial(BudgetTransformSetCoverToHittingSet) by {
    transform_sc_hs_is_polynomial();
  }
  assert IsPolynomial(BudgetSetCoverToHittingSetOutputSize) by {
    sc_hs_output_size_is_polynomial();
  }
}
