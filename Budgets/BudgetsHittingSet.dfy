include "../Problems/SetSystemRepresentation.dfy"
include "../Arithmetic/PolynomialBounds.dfy"
include "../Foundations/ExactCollectionSizes.dfy"
include "../Foundations/RepresentationCosts.dfy"
include "BudgetsIncidence.dfy"

lemma verify_hitting_set_is_polynomial()
  ensures HasPolynomialBound(BudgetVerifyHittingSet, VerifyHittingSetBudgetCoefficient, 15)
  ensures IsPolynomial(BudgetVerifyHittingSet)
  ensures IsMonotonic(BudgetVerifyHittingSet)
{
  polynomial_witness(BudgetVerifyHittingSet, VerifyHittingSetBudgetCoefficient, 15);
  power_budget_is_monotonic(BudgetVerifyHittingSet, VerifyHittingSetBudgetCoefficient, 15);
}

lemma hitting_set_certificate_size_is_polynomial()
  ensures HasPolynomialBound(BudgetHittingSetCertificateSize, HittingSetCertificateSizeCoefficient, 1)
  ensures IsPolynomial(BudgetHittingSetCertificateSize)
  ensures IsMonotonic(BudgetHittingSetCertificateSize)
{
  polynomial_witness(BudgetHittingSetCertificateSize, HittingSetCertificateSizeCoefficient, 1);
  reveal IsMonotonic();
}

// Optional instance-only bound for verification with a short certificate.
lemma verify_hitting_set_short_is_polynomial()
  ensures HasPolynomialBound(BudgetVerifyHittingSetShort,
    ShortCertificateTimeCoefficient(VerifyHittingSetBudgetCoefficient, 15, HittingSetCertificateSizeCoefficient), 15)
  ensures IsPolynomial(BudgetVerifyHittingSetShort)
{
  reveal BudgetVerifyHittingSetShort();
  verify_hitting_set_is_polynomial();
  short_certificate_time_is_polynomial(
    BudgetVerifyHittingSetShort, VerifyHittingSetBudgetCoefficient, 15,
    HittingSetCertificateSizeCoefficient, 1);
}

lemma transform_sc_hs_is_polynomial()
  ensures HasPolynomialBound(BudgetTransformSetCoverToHittingSet, SetCoverToHittingSetBudgetCoefficient, 42)
  ensures IsPolynomial(BudgetTransformSetCoverToHittingSet)
  ensures IsMonotonic(BudgetTransformSetCoverToHittingSet)
{
  polynomial_witness(BudgetTransformSetCoverToHittingSet, SetCoverToHittingSetBudgetCoefficient, 42);
  power_budget_is_monotonic(BudgetTransformSetCoverToHittingSet, SetCoverToHittingSetBudgetCoefficient, 42);
}

lemma sc_hs_output_size_is_polynomial()
  ensures HasPolynomialBound(BudgetSetCoverToHittingSetOutputSize, IncidenceOutputSizeCoefficient, 12)
  ensures IsPolynomial(BudgetSetCoverToHittingSetOutputSize)
  ensures IsMonotonic(BudgetSetCoverToHittingSetOutputSize)
{
  polynomial_witness(BudgetSetCoverToHittingSetOutputSize, IncidenceOutputSizeCoefficient, 12);
  power_budget_is_monotonic(BudgetSetCoverToHittingSetOutputSize, IncidenceOutputSizeCoefficient, 12);
}

lemma verify_hitting_set_short_input_bound<T>(instance:SetSystemInstance<T>, certificate:Set<T>, weight:T -> nat)
  requires certificate.Size(weight) <= BudgetHittingSetCertificateSize(instance.Size(weight))
  ensures BudgetVerifyHittingSet(HittingSetInputSize(instance, certificate, weight)) <=
    BudgetVerifyHittingSetShort(instance.Size(weight))
{
  reveal BudgetVerifyHittingSetShort();
  verify_hitting_set_is_polynomial();
  hitting_set_certificate_size_is_polynomial();
  short_certificate_time_bound(
    BudgetVerifyHittingSet, BudgetHittingSetCertificateSize,
    VerifyHittingSetBudgetCoefficient, 15, HittingSetCertificateSizeCoefficient, 1,
    instance.Size(weight), certificate.Size(weight));
}

lemma verify_hitting_set_input_bound<T>(instance:SetSystemInstance<T>, certificate:Set<T>, weight:T -> nat)
  ensures BudgetVerifyHittingSetPhase(HittingSetInputSizeBound(instance, certificate, weight)) <=
    BudgetVerifyHittingSet(HittingSetInputSize(instance, certificate, weight))
{
  var input := HittingSetInputSize(instance, certificate, weight);
  var n := HittingSetInputSizeBound(instance, certificate, weight);
  hitting_set_input_size_bound_polynomial(instance, certificate, weight);
  hitting_set_verification_budget_polynomial(n);
  polynomial_size_substitution(input, n, BudgetVerifyHittingSetPhase(n), 16, 3, 64, 5);
}

// Every correct certificate is a subset of the universe, giving a linear
// bound on its exact size for any leaf weights.
lemma hitting_set_certificate_instance_size_bound<T>(instance:SetSystemInstance<T>, certificate:Set<T>, weight:T -> nat)
  requires certificate.Model() <= instance.universe.Model()
  ensures certificate.Size(weight) <= BudgetHittingSetCertificateSize(instance.Size(weight))
{
  size_subset_set(certificate.Model(), instance.universe.Model(), weight);
}

lemma transform_sc_hs_input_bound<T>(instance:SetSystemInstance<T>, weight:T -> nat)
  ensures BudgetBuildIncidenceFamily(instance.SizeBound(weight)) <= BudgetTransformSetCoverToHittingSet(instance.Size(weight))
{
  var n := instance.SizeBound(weight);
  set_system_instance_size_bound_polynomial(instance, weight);
  incidence_budget_polynomial(n);
  polynomial_size_substitution(instance.Size(weight), n, BudgetBuildIncidenceFamily(n), 12, 3, 13*2048, 14);
}

lemma transform_sc_hs_output_size_bound<T>(instance:SetSystemInstance<T>, r:HittingSetSetInstance<T>, weight:T -> nat)
  requires r.universe.SizeBound(weight) <= instance.SizeBound(weight)
  requires r.sets.SizeBound(weight) <= IncidenceConstructionSizeBound(instance.SizeBound(weight))
  requires r.k == instance.k
  ensures r.Size(weight) <= BudgetSetCoverToHittingSetOutputSize(instance.Size(weight))
{
  incidence_output_size_polynomial(instance, r, weight);
}

lemma hitting_set_input_size_bound_polynomial<T>(instance:SetSystemInstance<T>, certificate:Set<T>, weight:T -> nat)
  ensures var input := HittingSetInputSize(instance, certificate, weight);
    input <= HittingSetInputSizeBound(instance, certificate, weight) <= 16*NatPower(input+1, 3)
{
  var input := HittingSetInputSize(instance, certificate, weight);
  set_system_instance_size_bound_polynomial(instance, weight);
  weighted_monomial_bound(instance.Size(weight)+1, input, 3, 3, 12);
  weighted_monomial_bound(certificate.Size(weight)+1, input, 2, 3, 4);
  reveal HittingSetInputSizeBound();
}

lemma hitting_set_verification_budget_polynomial(n:nat)
  ensures BudgetVerifyHittingSetPhase(n) <= 64*NatPower(n+1, 5)
{
  reveal BudgetVerifyHittingSetPhase(), BudgetCheckHittingSetSubset(), BudgetCheckHittingSetMember();
  budget_operation_polynomial(n);
  var primitiveBudget := BudgetOperation(n);
  polynomial_product_bound(n, n, BudgetCheckHittingSetElement(n), 1, 16, 1, 3);
  polynomial_sum_bound(n, primitiveBudget, n*BudgetCheckHittingSetElement(n), 4, 16, 3, 4, 4);
  polynomial_sum_bound(n, 4*primitiveBudget, n*BudgetCheckHittingSetElement(n), 16, 16, 3, 4, 4);
  polynomial_product_bound(n, n, BudgetCheckHittingSetMember(n), 1, 32, 1, 4);
  polynomial_sum_bound(n, 3*primitiveBudget, BudgetCheckHittingSetSubset(n), 12, 20, 3, 4, 4);
  polynomial_sum_bound(n, 3*primitiveBudget+BudgetCheckHittingSetSubset(n),
    n*BudgetCheckHittingSetMember(n), 32, 32, 4, 5, 5);
}

// Public budgets in canonical sizes.
ghost function BudgetVerifyHittingSet(n:nat):nat
{ VerifyHittingSetBudgetCoefficient*NatPower(n+1, 15) }

ghost function BudgetHittingSetCertificateSize(n:nat):nat
{ n }

ghost function {:opaque} BudgetVerifyHittingSetShort(n:nat):nat
{
  ShortCertificateTimeBound(
    n, VerifyHittingSetBudgetCoefficient, 15, HittingSetCertificateSizeCoefficient, 1)
}

ghost function BudgetTransformSetCoverToHittingSet(n:nat):nat
{ SetCoverToHittingSetBudgetCoefficient*NatPower(n+1, 42) }

ghost function BudgetSetCoverToHittingSetOutputSize(n:nat):nat
{ IncidenceOutputSizeCoefficient*NatPower(n+1, 12) }

// Phase budgets and supporting measures.
ghost function {:opaque} BudgetVerifyHittingSetPhase(n:nat):(budget:nat)
  ensures 2*BudgetOperation(n) <= budget
  ensures 2*BudgetOperation(n)+BudgetCheckHittingSetSubset(n) <= budget
  ensures 3*BudgetOperation(n)+BudgetCheckHittingSetSubset(n)+n*BudgetCheckHittingSetMember(n) <= budget
{ 3*BudgetOperation(n)+BudgetCheckHittingSetSubset(n)+n*BudgetCheckHittingSetMember(n) }

ghost function {:opaque} BudgetCheckHittingSetSubset(n:nat):(budget:nat)
  ensures BudgetOperation(n)+n*BudgetCheckHittingSetElement(n) <= budget
{ BudgetOperation(n)+n*BudgetCheckHittingSetElement(n) }

ghost function {:opaque} BudgetCheckHittingSetMember(n:nat):(budget:nat)
  ensures 4*BudgetOperation(n)+n*BudgetCheckHittingSetElement(n) <= budget
{ 4*BudgetOperation(n)+n*BudgetCheckHittingSetElement(n) }

ghost function BudgetCheckHittingSetElement(n:nat):nat { 4*BudgetOperation(n) }

ghost const VerifyHittingSetBudgetCoefficient:nat := 64*NatPower(17, 5)
ghost const HittingSetCertificateSizeCoefficient:nat := 1
ghost const SetCoverToHittingSetBudgetCoefficient:nat := (13*2048)*NatPower(13, 14)
