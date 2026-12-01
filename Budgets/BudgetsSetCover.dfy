include "BudgetsIncidence.dfy"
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
  ensures HasPolynomialBound(BudgetVerifySetCover, VerifySetCoverBudgetCoefficient, 15)
  ensures IsPolynomial(BudgetVerifySetCover)
  ensures IsMonotonic(BudgetVerifySetCover)
{
  polynomial_witness(BudgetVerifySetCover, VerifySetCoverBudgetCoefficient, 15);
  power_budget_is_monotonic(BudgetVerifySetCover, VerifySetCoverBudgetCoefficient, 15);
}

lemma set_cover_certificate_size_is_polynomial()
  ensures HasPolynomialBound(BudgetSetCoverCertificateSize, SetCoverCertificateSizeCoefficient, 1)
  ensures IsPolynomial(BudgetSetCoverCertificateSize)
  ensures IsMonotonic(BudgetSetCoverCertificateSize)
{
  polynomial_witness(BudgetSetCoverCertificateSize, SetCoverCertificateSizeCoefficient, 1);
  reveal IsMonotonic();
}

// Optional corollary (not strictly required under Arora-Barak's |x| + |u| bound):
// polynomiality of verification time in instance size alone for short certificates.
lemma verify_set_cover_short_is_polynomial()
  ensures HasPolynomialBound(BudgetVerifySetCoverShort,
    ShortCertificateTimeCoefficient(VerifySetCoverBudgetCoefficient, 15, SetCoverCertificateSizeCoefficient), 15)
  ensures IsPolynomial(BudgetVerifySetCoverShort)
{
  reveal BudgetVerifySetCoverShort();
  verify_set_cover_is_polynomial();
  short_certificate_time_is_polynomial(
    BudgetVerifySetCoverShort, VerifySetCoverBudgetCoefficient, 15,
    SetCoverCertificateSizeCoefficient, 1);
}

lemma transform_hs_sc_is_polynomial()
  ensures HasPolynomialBound(BudgetTransformHittingSetToSetCover, HittingSetToSetCoverBudgetCoefficient, 42)
  ensures IsPolynomial(BudgetTransformHittingSetToSetCover)
  ensures IsMonotonic(BudgetTransformHittingSetToSetCover)
{
  polynomial_witness(BudgetTransformHittingSetToSetCover, HittingSetToSetCoverBudgetCoefficient, 42);
  power_budget_is_monotonic(BudgetTransformHittingSetToSetCover, HittingSetToSetCoverBudgetCoefficient, 42);
}

lemma hs_sc_output_size_is_polynomial()
  ensures HasPolynomialBound(BudgetHittingSetToSetCoverOutputSize, HittingSetToSetCoverOutputSizeCoefficient, 12)
  ensures IsPolynomial(BudgetHittingSetToSetCoverOutputSize)
  ensures IsMonotonic(BudgetHittingSetToSetCoverOutputSize)
{
  polynomial_witness(BudgetHittingSetToSetCoverOutputSize, HittingSetToSetCoverOutputSizeCoefficient, 12);
  power_budget_is_monotonic(BudgetHittingSetToSetCoverOutputSize, HittingSetToSetCoverOutputSizeCoefficient, 12);
}

// Other results and auxiliary lemmas

// Bounds in canonical sizes

// With a short certificate, the verifier budget is bounded in the instance size alone.
// Optional corollary (not strictly required under Arora-Barak's |x| + |u| bound).
lemma verify_set_cover_short_input_bound<T>(instance:SetSystemInstance<T>, certificate:SetSet<T>, weight:T -> nat)
  requires certificate.Size(weight) <= BudgetSetCoverCertificateSize(instance.Size(weight))
  ensures BudgetVerifySetCover(SetCoverInputSize(instance, certificate, weight)) <=
    BudgetVerifySetCoverShort(instance.Size(weight))
{
  reveal BudgetVerifySetCoverShort();
  verify_set_cover_is_polynomial();
  set_cover_certificate_size_is_polynomial();
  short_certificate_time_bound(
    BudgetVerifySetCover, BudgetSetCoverCertificateSize,
    VerifySetCoverBudgetCoefficient, 15, SetCoverCertificateSizeCoefficient, 1,
    instance.Size(weight), certificate.Size(weight));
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

lemma transform_hs_sc_input_bound<T>(instance:SetSystemInstance<T>, weight:T -> nat)
  ensures BudgetTransformHittingSetToSetCoverPhase(instance.SizeBound(weight)) <=
    BudgetTransformHittingSetToSetCover(instance.Size(weight))
{
  var input := instance.Size(weight);
  var size := instance.SizeBound(weight);
  set_system_instance_size_bound_polynomial(instance, weight);
  hitting_set_budget_polynomial(size);
  polynomial_size_substitution(input, size, BudgetTransformHittingSetToSetCoverPhase(size), 12, 3, 43008, 14);
}

lemma transform_hs_sc_output_size_bound<T>(instance:SetSystemInstance<T>, r:SetCoverSetInstance<T>, weight:T -> nat)
  requires r.universe.SizeBound(weight) <= instance.SizeBound(weight)
  requires r.sets.SizeBound(weight) <= IncidenceConstructionSizeBound(instance.SizeBound(weight))
  requires NatBits(r.k) <= NatBits(instance.k)
  ensures r.Size(weight) <= BudgetHittingSetToSetCoverOutputSize(instance.Size(weight))
{
  incidence_output_size_polynomial(instance, r, weight);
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

lemma hitting_set_budget_polynomial(n:nat)
  ensures BudgetTransformHittingSetToSetCoverPhase(n) <= 43008*NatPower(n+1, 14)
{
  var size := IncidenceConstructionSizeBound(n);
  var operation := BudgetOperation(size);
  var singletons := n*BudgetAddSingletonSourceSet(size);
  incidence_primitive_polynomial(n);
  incidence_budget_polynomial(n);
  polynomial_product_bound(n, 2, operation, 2, 2048, 0, 12);
  polynomial_product_bound(n, n, BudgetAddSingletonSourceSet(size), 1, 6*2048, 1, 12);
  polynomial_sum_bound(n, 2*operation, singletons, 2*2048, 6*2048, 12, 13, 13);
  polynomial_sum_bound(n, 2*operation+singletons, BudgetBuildIncidenceFamily(n), 8*2048, 13*2048, 13, 14, 14);
}


// Public budgets in canonical sizes

ghost function BudgetVerifySetCover(n:nat):nat
{ VerifySetCoverBudgetCoefficient*NatPower(n+1, 15) }

ghost function BudgetSetCoverCertificateSize(n:nat):nat
{ n }

// Optional corollary (not strictly required under Arora-Barak's |x| + |u| bound):
// polynomial verifier bound in instance size alone when given a short certificate.
ghost function {:opaque} BudgetVerifySetCoverShort(n:nat):nat
{
  ShortCertificateTimeBound(
    n, VerifySetCoverBudgetCoefficient, 15, SetCoverCertificateSizeCoefficient, 1)
}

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
  ensures var size := IncidenceConstructionSizeBound(n);
    4*BudgetOperation(size)+n*BudgetAddSingletonSourceSet(size) <= budget
  ensures 2*BudgetOperation(IncidenceConstructionSizeBound(n))+BudgetBuildIncidenceFamily(n) <= budget
{
  var size := IncidenceConstructionSizeBound(n);
  2*BudgetOperation(size)+n*BudgetAddSingletonSourceSet(size)+BudgetBuildIncidenceFamily(n)
}

ghost function BudgetAddSingletonSourceSet(size:nat):nat
{ 6*BudgetOperation(size) }

// Constants

// Fixed cost envelope in canonical verifier input size, including the candidate.
ghost const VerifySetCoverBudgetCoefficient:nat := 64*NatPower(22, 5)

// Fixed cost envelope in canonical source instance size.
ghost const HittingSetToSetCoverBudgetCoefficient:nat := 43008*NatPower(13, 14)

// Fixed output-size envelope in canonical source instance size.
ghost const HittingSetToSetCoverOutputSizeCoefficient:nat := IncidenceOutputSizeCoefficient

ghost const SetCoverCertificateSizeCoefficient:nat := 1
