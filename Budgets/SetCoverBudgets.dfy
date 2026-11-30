include "../Foundations/RepresentationBounds.dfy"
include "../Problems/SetSystemRepresentation.dfy"
include "../Problems/SetCover.dfy"
include "../Problems/HittingSet.dfy"
include "../Arithmetic/PolynomialBounds.dfy"
include "../Foundations/ExactCollectionSizes.dfy"
include "../Foundations/CollectionLaws.dfy"
include "../Foundations/LoopCosts.dfy"
include "../Arithmetic/CostedArithmetic.dfy"

/*
Formally demonstrates that the function bounds established in the verifications and 
transformations (verification time, transformation time, short certificate size, and
transformation output size) are polynomial, using the generic and reusable IsPolynomial
and HasPolynomialBound predicates.
*/

// Main results

lemma verify_set_cover_is_polynomial()
  ensures HasPolynomialBound((n:nat) => true, (n:nat) => n, BudgetVerifySetCover, VerifySetCoverBudgetCoefficient, 15)
  ensures IsPolynomial((n:nat) => true, (n:nat) => n, BudgetVerifySetCover)
{
  polynomial_witness((n:nat) => true, (n:nat) => n, BudgetVerifySetCover, VerifySetCoverBudgetCoefficient, 15);
}

lemma set_cover_certificate_size_is_polynomial()
  ensures HasPolynomialBound((n:nat) => true, (n:nat) => n, BudgetSetCoverCertificateSize, SetCoverCertificateSizeCoefficient, 1)
  ensures IsPolynomial((n:nat) => true, (n:nat) => n, BudgetSetCoverCertificateSize)
{
  polynomial_witness((n:nat) => true, (n:nat) => n, BudgetSetCoverCertificateSize, SetCoverCertificateSizeCoefficient, 1);
}

lemma transform_hitting_set_to_set_cover_is_polynomial()
  ensures HasPolynomialBound((n:nat) => true, (n:nat) => n, BudgetTransformHittingSetToSetCover, HittingSetToSetCoverBudgetCoefficient, 42)
  ensures IsPolynomial((n:nat) => true, (n:nat) => n, BudgetTransformHittingSetToSetCover)
{
  polynomial_witness((n:nat) => true, (n:nat) => n, BudgetTransformHittingSetToSetCover, HittingSetToSetCoverBudgetCoefficient, 42);
}

lemma hitting_set_to_set_cover_output_size_is_polynomial()
  ensures HasPolynomialBound((n:nat) => true, (n:nat) => n, BudgetHittingSetToSetCoverOutputSize, HittingSetToSetCoverOutputSizeCoefficient, 12)
  ensures IsPolynomial((n:nat) => true, (n:nat) => n, BudgetHittingSetToSetCoverOutputSize)
{
  polynomial_witness((n:nat) => true, (n:nat) => n, BudgetHittingSetToSetCoverOutputSize, HittingSetToSetCoverOutputSizeCoefficient, 12);
}

// Other results and auxiliary lemmas

// Bounds in canonical sizes

// With a short certificate, the verifier budget is bounded in the instance size alone.
lemma verify_set_cover_short_input_bound<T>(instance:SetSystemInstance<T>, certificate:SetSet<T>, weight:T -> nat)
  requires certificate.Size(weight) <= BudgetSetCoverCertificateSize(instance.Size(weight))
  ensures var instanceSize := instance.Size(weight);
    var input := SetCoverInputSize(instance, certificate, weight);
    BudgetVerifySetCover(input) <= VerifySetCoverBudgetCoefficient*NatPower(3, 15)*NatPower(instanceSize+1, 15)
{
  var input := SetCoverInputSize(instance, certificate, weight);
  var instanceSize := instance.Size(weight);
  assert input <= 2*instanceSize;
  polynomial_size_substitution(instanceSize, input, BudgetVerifySetCover(input), 2, 1, VerifySetCoverBudgetCoefficient, 15);
}

lemma verify_set_cover_input_bound<T>(instance:SetSystemInstance<T>, certificate:SetSet<T>, weight:T -> nat)
  ensures BudgetVerifySetCoverPhase(SetCoverInputSizeBound(instance, certificate, weight)) <=
          BudgetVerifySetCover(SetCoverInputSize(instance, certificate, weight))
{
  var input := SetCoverInputSize(instance, certificate, weight);
  var size := SetCoverInputSizeBound(instance, certificate, weight);
  set_cover_input_size_bound_polynomial(instance, certificate, weight);
  set_cover_budget_polynomial(size);
  polynomial_size_substitution(input, size, BudgetVerifySetCoverPhase(size), 21, 3, 64, 5);
}

// Every correct certificate is a subset of S. This exact linear result needs
// neither a universe-cardinality estimate nor a bound on the numeric value of k.
lemma set_cover_certificate_instance_size_bound<T>(instance:SetSystemInstance<T>, certificate:SetSet<T>, weight:T -> nat)
  requires certificate.Model() <= instance.sets.Model()
  ensures certificate.Size(weight) <= BudgetSetCoverCertificateSize(instance.Size(weight))
{
  size_subset_set(certificate.Model(), instance.sets.Model(), member => Size_set(member, weight));
}

lemma transform_hitting_set_to_set_cover_input_bound<T>(instance:SetSystemInstance<T>, weight:T -> nat)
  ensures BudgetTransformHittingSetToSetCoverPhase(instance.SizeBound(weight)) <=
    BudgetTransformHittingSetToSetCover(instance.Size(weight))
{
  var input := instance.Size(weight);
  var size := instance.SizeBound(weight);
  set_system_instance_size_bound_polynomial(instance, weight);
  hitting_set_budget_polynomial(size);
  polynomial_size_substitution(input, size, BudgetTransformHittingSetToSetCoverPhase(size), 17, 3, 43008, 14);
}

lemma transform_hitting_set_to_set_cover_output_size_bound<T>(instance:SetSystemInstance<T>, r:SetCoverSetInstance<T>, weight:T -> nat)
  requires r.universe.Model() == instance.sets.Model()
  requires r.sets.SizeBound(weight) <= HittingSetConstructionSizeBound(instance.SizeBound(weight))
  requires NatBits(r.k) <= NatBits(instance.k)
  ensures r.Size(weight) <= BudgetHittingSetToSetCoverOutputSize(instance.Size(weight))
{
  var input := instance.Size(weight);
  var n := instance.SizeBound(weight);
  var output := r.Size(weight);
  reveal r.SizeBound();
  assert r.universe.SizeBound(weight) == instance.sets.SizeBound(weight);
  hitting_set_construction_size_bound_polynomial(n);
  polynomial_degree_weaken(n, 1+2*n, 3, 1, 4);
  set_system_instance_size_bound_polynomial(instance, weight);
  polynomial_size_substitution(input, n, output, 17, 3, 10, 4);
}


// Internal phase and representation bounds

lemma set_cover_input_size_bound_polynomial<T>(instance:SetSystemInstance<T>, certificate:SetSet<T>, weight:T -> nat)
  ensures var input := SetCoverInputSize(instance, certificate, weight);
    input <= SetCoverInputSizeBound(instance, certificate, weight) <= 21*NatPower(input+1, 3)
{
  var input := SetCoverInputSize(instance, certificate, weight);
  var instanceSize := instance.Size(weight);
  var certificateSize := certificate.Size(weight);
  set_system_instance_size_bound_polynomial(instance, weight);
  weighted_monomial_bound(instanceSize+1, input, 3, 3, 12);
  weighted_monomial_bound(certificateSize+1, input, 3, 3, 7);
  reveal SetCoverInputSizeBound();
}

lemma set_system_instance_size_bound_polynomial<T>(instance:SetSystemInstance<T>, weight:T -> nat)
  ensures var input := instance.Size(weight);
    input <= instance.SizeBound(weight) <= 12*NatPower(input+1, 3)
{
  var U, S, k := instance.universe, instance.sets, instance.k;
  var input := instance.Size(weight);
  weighted_monomial_bound(U.Size(weight)+1, input, 2, 3, 4);
  weighted_monomial_bound(S.Size(weight)+1, input, 3, 3, 7);
  weighted_monomial_bound(1+NatBits(k), input, 1, 3, 1);
  reveal instance.SizeBound();
}

// Polynomial primitive work in the public size envelope; no structural-only
// bound is reused as a bit-cost theorem.
lemma set_cover_budget_polynomial(n:nat)
  ensures BudgetVerifySetCoverPhase(n) <= 64*NatPower(n+1,5)
{
  reveal BudgetVerifySetCoverPhase(), BudgetIsSubset(), BudgetCheckUniverseElement();
  budget_operation_polynomial(n);
  var primitiveBudget := BudgetOperation(n);
  polynomial_product_bound(n,n,BudgetIsSubsetStep(n),1,16,1,3);
  polynomial_sum_bound(n,primitiveBudget,n*BudgetIsSubsetStep(n),4,16,3,4,4);
  polynomial_product_bound(n,n,BudgetCheckCoverSet(n),1,16,1,3);
  polynomial_sum_bound(n,4*primitiveBudget,n*BudgetCheckCoverSet(n),16,16,3,4,4);
  polynomial_product_bound(n,n,BudgetCheckUniverseElement(n),1,32,1,4);
  polynomial_sum_bound(n,3*primitiveBudget,BudgetIsSubset(n),12,20,3,4,4);
  polynomial_sum_bound(n,3*primitiveBudget+BudgetIsSubset(n),n*BudgetCheckUniverseElement(n),32,32,4,5,5);
}

lemma {:isolate_assertions} hitting_set_budget_polynomial(n:nat)
  ensures BudgetTransformHittingSetToSetCoverPhase(n) <= 43008*NatPower(n+1,14)
{
  var size := HittingSetConstructionSizeBound(n);
  var primitiveBudget := BudgetOperation(size);
  reveal BudgetBuildIncidenceSet();
  hitting_set_primitive_polynomial(n);
  polynomial_product_bound(n,4,primitiveBudget,4,2048,0,12);
  polynomial_product_bound(n,n,6*primitiveBudget,1,6*2048,1,12);
  polynomial_product_bound(n,n,5*primitiveBudget,1,5*2048,1,12);
  polynomial_sum_bound(n,4*primitiveBudget,n*(5*primitiveBudget),4*2048,5*2048,12,13,13);
  polynomial_sum_bound(n,4*primitiveBudget+n*(5*primitiveBudget),2*primitiveBudget,9*2048,2*2048,13,12,13);
  polynomial_product_bound(n,n,BudgetBuildIncidenceSet(n),1,11*2048,1,13);
  polynomial_sum_bound(n,4*primitiveBudget,n*BudgetAddSingletonSourceSet(size),
    4*2048,6*2048,12,13,14);
  polynomial_sum_bound(n,4*primitiveBudget+n*BudgetAddSingletonSourceSet(size),
    n*BudgetBuildIncidenceSet(n),10*2048,11*2048,14,14,14);
}

lemma hitting_set_primitive_polynomial(n:nat)
  ensures BudgetOperation(HittingSetConstructionSizeBound(n)) <= 2048*NatPower(n+1,12)
{
  var size := HittingSetConstructionSizeBound(n);
  budget_operation_polynomial(size);
  hitting_set_construction_size_bound_polynomial(n);
  polynomial_size_substitution(n,size,BudgetOperation(size),7,4,4,3);
  assert {:fuel NatPower,4} NatPower(8,3) == 512;
}

// Bound the construction's representation sizes in the source scale.
lemma hitting_set_construction_size_bound_polynomial(n:nat)
  ensures HittingSetConstructionSizeBound(n) <= 7*NatPower(n+1,4)
{
  reveal HittingSetConstructionSizeBound();
  polynomial_product_bound(n,n,1+n,1,1,1,1);
  structural_volume_bound_polynomial(n,n*(1+n),n,1,2);
  representation_size_bound_polynomial(n*(1+n*(1+n)), SetEntryWidth(n+1), n, 2, 3, 3);
}

// A fixed output universe may contain repeated or empty incidence sets of sets.
// Bound its dimensions and all leaves once, before the executable traversal.
lemma hitting_set_output_size_bound<T>(S:SetSet<T>, SS:SetSetSet<T>, weight:T -> nat, n:nat)
  requires S.Valid() && SS.Valid()
  requires SS.UCardinality() <= n && S.Cardinality() <= n && S.Cardinality1() <= n
  requires S.LeafBits(weight) <= n+1
  requires forall setSet | setSet in SS.Universe() :: setSet <= S.Model()
  ensures SS.USizeBound(weight) <= HittingSetConstructionSizeBound(n)
{
  forall setSet | setSet in SS.Universe()
    ensures |setSet| <= n && MaxCardinality_set(setSet) <= n
    ensures MaxLeafBits_setset(setSet,weight) <= n+1
  {
    subset_cardinality_bound_set(setSet,S.Model());
    max_by_monotonic(setSet,S.Model(),item => |item|);
    representation_subset_setset(setSet,S.Model(),weight);
  }
  SS.u_cardinality1_bound(n);
  SS.u_cardinality2_bound(n);
  SS.u_volume_bound(n,n,n);
  SS.u_leaf_bits_bound(n+1,weight);
  SS.u_size_bound(n*(1+n*(1+n)),n+1,weight);
  reveal HittingSetConstructionSizeBound();
}

// Public budgets in canonical sizes

ghost function BudgetVerifySetCover(n:nat):nat
{ VerifySetCoverBudgetCoefficient*NatPower(n+1, 15) }

ghost function BudgetSetCoverCertificateSize(n:nat):nat
{ n }

ghost function BudgetTransformHittingSetToSetCover(n:nat):nat
{ HittingSetToSetCoverBudgetCoefficient*NatPower(n+1, 42) }

ghost function BudgetHittingSetToSetCoverOutputSize(n:nat):nat
{ HittingSetToSetCoverOutputSizeCoefficient*NatPower(n+1, 12) }

// Phase budgets and supporting measures

ghost function {:opaque} BudgetVerifySetCoverPhase(n:nat):(budget:nat)
  ensures 2*BudgetOperation(n) <= budget
  ensures 2*BudgetOperation(n)+BudgetIsSubset(n) <= budget
  ensures 3*BudgetOperation(n)+BudgetIsSubset(n)+n*BudgetCheckUniverseElement(n) <= budget
{ 3*BudgetOperation(n)+BudgetIsSubset(n)+n*BudgetCheckUniverseElement(n) }

ghost function {:opaque} BudgetIsSubset(n:nat):(budget:nat)
  ensures BudgetOperation(n)+n*BudgetIsSubsetStep(n) <= budget
{ BudgetOperation(n)+n*BudgetIsSubsetStep(n) }

ghost function BudgetIsSubsetStep(n:nat):nat { 4*BudgetOperation(n) }

ghost function {:opaque} BudgetCheckUniverseElement(n:nat):(budget:nat)
  ensures 4*BudgetOperation(n)+n*BudgetCheckCoverSet(n) <= budget
{ 4*BudgetOperation(n)+n*BudgetCheckCoverSet(n) }

ghost function BudgetCheckCoverSet(n:nat):nat { 4*BudgetOperation(n) }

ghost function BudgetTransformHittingSetToSetCoverPhase(n:nat):(budget:nat)
  ensures var size := HittingSetConstructionSizeBound(n);
    4*BudgetOperation(size)+n*BudgetAddSingletonSourceSet(size) <= budget
  ensures var size := HittingSetConstructionSizeBound(n);
    4*BudgetOperation(size)+n*BudgetBuildIncidenceSet(n) <= budget
{
  var size := HittingSetConstructionSizeBound(n);
  var setup := 4*BudgetOperation(size);
  var singletons := n*BudgetAddSingletonSourceSet(size);
  var incidences := n*BudgetBuildIncidenceSet(n);
  assert setup+singletons <= setup+singletons+incidences;
  assert setup+incidences <= setup+singletons+incidences;
  setup+singletons+incidences
}

// Bounds receiver sizes and the total external operand size of each
// construction operation, including sets of sets of sets.
ghost function {:opaque} HittingSetConstructionSizeBound(n:nat):(size:nat)
  ensures n <= size && 1 <= size
{ RepresentationSizeBound(n*(1+n*(1+n)), SetEntryWidth(n+1)) }

ghost function BudgetAddSingletonSourceSet(size:nat):nat
{ 6*BudgetOperation(size) }

ghost function {:opaque} BudgetBuildIncidenceSet(n:nat):(budget:nat)
  ensures var size := HittingSetConstructionSizeBound(n);
    4*BudgetOperation(size)+n*BudgetAddIncidentSourceSet(size)+2*BudgetOperation(size) <= budget
{
  var size := HittingSetConstructionSizeBound(n);
  4*BudgetOperation(size)+n*BudgetAddIncidentSourceSet(size)+2*BudgetOperation(size)
}

ghost function BudgetAddIncidentSourceSet(size:nat):nat
{ 5*BudgetOperation(size) }

// Constants

// Fixed cost envelope in canonical verifier input size, including the candidate.
ghost const VerifySetCoverBudgetCoefficient:nat := 64*NatPower(22, 5)

// Fixed cost envelope in canonical source instance size.
ghost const HittingSetToSetCoverBudgetCoefficient:nat := 43008*NatPower(18, 14)

// Fixed output-size envelope in canonical source instance size.
ghost const HittingSetToSetCoverOutputSizeCoefficient:nat := 10*NatPower(18, 4)

ghost const SetCoverCertificateSizeCoefficient:nat := 1
