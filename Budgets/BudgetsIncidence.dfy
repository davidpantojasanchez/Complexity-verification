include "../Problems/SetSystemRepresentation.dfy"
include "../Foundations/RepresentationBounds.dfy"

lemma incidence_budget_polynomial(n:nat)
  ensures BudgetBuildIncidenceFamily(n) <= (13*2048)*NatPower(n+1, 14)
{
  var size := IncidenceConstructionSizeBound(n);
  var operation := BudgetOperation(size);
  incidence_primitive_polynomial(n);
  polynomial_product_bound(n, n, BudgetAddIncidentSourceSet(size), 1, 5*2048, 1, 12);
  polynomial_sum_bound(n, 6*operation, n*BudgetAddIncidentSourceSet(size), 6*2048, 5*2048, 12, 13, 13);
  polynomial_product_bound(n, n, BudgetBuildIncidenceFamilyStep(n), 1, 11*2048, 1, 13);
  polynomial_sum_bound(n, 2*operation, n*BudgetBuildIncidenceFamilyStep(n), 2*2048, 11*2048, 12, 14, 14);
}

lemma incidence_output_size_polynomial<T>(instance:SetSystemInstance<T>, r:SetSystemSetInstance<T>, weight:T -> nat)
  requires r.universe.SizeBound(weight) <= instance.SizeBound(weight)
  requires r.sets.SizeBound(weight) <= IncidenceConstructionSizeBound(instance.SizeBound(weight))
  requires NatBits(r.k) <= NatBits(instance.k)
  ensures r.Size(weight) <= IncidenceOutputSizeCoefficient*NatPower(instance.Size(weight)+1, 12)
{
  var n := instance.SizeBound(weight);
  incidence_construction_size_bound_polynomial(n);
  polynomial_degree_weaken(n, 1+2*n, 3, 1, 4);
  set_system_instance_size_bound_polynomial(instance, weight);
  polynomial_size_substitution(instance.Size(weight), n, r.Size(weight), 12, 3, 10, 4);
}

lemma incidence_primitive_polynomial(n:nat)
  ensures BudgetOperation(IncidenceConstructionSizeBound(n)) <= 2048*NatPower(n+1, 12)
{
  var size := IncidenceConstructionSizeBound(n);
  budget_operation_polynomial(size);
  incidence_construction_size_bound_polynomial(n);
  polynomial_size_substitution(n, size, BudgetOperation(size), 7, 4, 4, 3);
  assert {:fuel NatPower,4} NatPower(8,3) == 512;
}

lemma incidence_construction_size_bound_polynomial(n:nat)
  ensures IncidenceConstructionSizeBound(n) <= 7*NatPower(n+1, 4)
{
  reveal IncidenceConstructionSizeBound();
  polynomial_product_bound(n, n, 1+n, 1, 1, 1, 1);
  structural_volume_bound_polynomial(n, n*(1+n), n, 1, 2);
  representation_size_bound_polynomial(n*(1+n*(1+n)), SetEntryWidth(n+1), n, 2, 3, 3);
}

// Each output member is a subfamily of the source family.
lemma incidence_family_size_bound<T>(S:SetSet<T>, family:SetSetSet<T>, weight:T -> nat, n:nat)
  requires family.Valid()
  requires family.UCardinality() <= n && S.SizeBound(weight) <= n
  requires forall member | member in family.Universe() :: member <= S.Model()
  ensures family.USizeBound(weight) <= IncidenceConstructionSizeBound(n)
{
  forall member | member in family.Universe()
    ensures |member| <= n && MaxCardinality_set(member) <= n
    ensures MaxLeafBits_setset(member, weight) <= n+1
  {
    subset_cardinality_bound_set(member, S.Model());
    max_by_monotonic(member, S.Model(), item => |item|);
    representation_subset_setset(member, S.Model(), weight);
  }
  family.u_cardinality1_bound(n);
  family.u_cardinality2_bound(n);
  family.u_volume_bound(n, n, n);
  family.u_leaf_bits_bound(n+1, weight);
  family.u_size_bound(n*(1+n*(1+n)), n+1, weight);
  reveal IncidenceConstructionSizeBound();
}

// Bound receivers and compound operands throughout incidence construction.
ghost function {:opaque} IncidenceConstructionSizeBound(n:nat):(size:nat)
  ensures n <= size && 1 <= size
{ RepresentationSizeBound(n*(1+n*(1+n)), SetEntryWidth(n+1)) }

ghost function {:opaque} BudgetBuildIncidenceFamily(n:nat):(budget:nat)
  ensures budget == 2*BudgetOperation(IncidenceConstructionSizeBound(n))+n*BudgetBuildIncidenceFamilyStep(n)
{ 2*BudgetOperation(IncidenceConstructionSizeBound(n))+n*BudgetBuildIncidenceFamilyStep(n) }

ghost function {:opaque} BudgetBuildIncidenceFamilyStep(n:nat):(budget:nat)
  ensures var size := IncidenceConstructionSizeBound(n);
    budget == 6*BudgetOperation(size)+n*BudgetAddIncidentSourceSet(size)
  ensures budget == 4*BudgetOperation(IncidenceConstructionSizeBound(n))+BudgetBuildIncidenceSet(n)
{ 4*BudgetOperation(IncidenceConstructionSizeBound(n))+BudgetBuildIncidenceSet(n) }

ghost function {:opaque} BudgetBuildIncidenceSet(n:nat):(budget:nat)
  ensures var size := IncidenceConstructionSizeBound(n);
    budget == 2*BudgetOperation(size)+n*BudgetAddIncidentSourceSet(size)
{
  var size := IncidenceConstructionSizeBound(n);
  2*BudgetOperation(size)+n*BudgetAddIncidentSourceSet(size)
}

ghost function BudgetAddIncidentSourceSet(size:nat):nat
{ 5*BudgetOperation(size) }

ghost const IncidenceOutputSizeCoefficient:nat := 10*NatPower(13, 4)
