include "../Foundations/RepresentationBounds.dfy"
include "../Arithmetic/PolynomialBounds.dfy"
include "../Problems/SetSystemRepresentation.dfy"

/*
Shared scalar size envelopes and phase budgets for set-label relabeling.
Includes the public size and counter budgets shared by both set systems.
*/

// Opaque size envelope covering ids, relabeled sets, and relabeled candidate tables.
ghost function {:opaque} RelabelSizeBound(n:nat):nat
{ RepresentationSizeBound(n*(1+n), MapEntryWidth(n)) }

ghost function {:opaque} BudgetRelabelStep(n:nat):nat
  ensures BudgetRelabelStep(n) == BudgetOperation(RelabelSizeBound(n))
{ BudgetOperation(RelabelSizeBound(n)) }

ghost function BudgetNumberSetsPhase(n:nat):nat
{ 2 * BudgetRelabelStep(n) + n * (4 * BudgetRelabelStep(n)) }

ghost function BudgetRelabelSetSetPhase(n:nat):nat
{ 2 * BudgetRelabelStep(n) + n * (5 * BudgetRelabelStep(n)) }

ghost function {:opaque} BudgetRelabelSetSetSetStep(n:nat):nat
{ 4 * BudgetRelabelStep(n) + BudgetRelabelSetSetPhase(n) }

ghost function BudgetRelabelSetSetSetPhase(n:nat):nat
{ 2 * BudgetRelabelStep(n) + n * BudgetRelabelSetSetSetStep(n) }

ghost function BudgetRelabelAnswersPhase(n:nat):nat
{ 2 * BudgetRelabelStep(n) + n * (6 * BudgetRelabelStep(n)) }

ghost function {:opaque} BudgetRelabelCandidateTableStep(n:nat):nat
{ 5 * BudgetRelabelStep(n) + BudgetRelabelAnswersPhase(n) }

ghost function BudgetRelabelCandidateTablePhase(n:nat):nat
{ 2 * BudgetRelabelStep(n) + n * BudgetRelabelCandidateTableStep(n) }

lemma relabel_bounds(n:nat)
  requires 1 <= n
  ensures n <= RelabelSizeBound(n)
  ensures 2*n <= RelabelSizeBound(n)
  ensures RepresentationSizeBound(n, SetEntryWidth(n)) <= RelabelSizeBound(n)
  ensures RepresentationSizeBound(n*(1+n), SetEntryWidth(n)) <= RelabelSizeBound(n)
  ensures RepresentationSizeBound(n, MapEntryWidth(n)) <= RelabelSizeBound(n)
  ensures RepresentationSizeBound(n, MapEntryWidth(n)) + n <= RelabelSizeBound(n)
  ensures RepresentationSizeBound(n*(1+n), MapEntryWidth(n)) <= RelabelSizeBound(n)
  ensures RelabelSizeBound(n) <= 4*NatPower(n+1, 3)
  ensures BudgetRelabelStep(n) <= 500*NatPower(n+1, 9)
{
  reveal RelabelSizeBound(), BudgetRelabelStep();
  var bound := RelabelSizeBound(n);
  representation_size_bound_monotonic(n, SetEntryWidth(n), n*(1+n), MapEntryWidth(n));
  representation_size_bound_monotonic(n*(1+n), SetEntryWidth(n), n*(1+n), MapEntryWidth(n));
  representation_size_bound_monotonic(n, MapEntryWidth(n), n*(1+n), MapEntryWidth(n));
  assert RepresentationSizeBound(n, MapEntryWidth(n)) + n <= bound by {
    multiplication_distributive(n, 1+2*n, 1);
    assert n*(1+2*n) + n == n*(2+2*n);
    assert 2+2*n == 2*(1+n);
    assert 2 <= 1+2*n;
    nonnegative_product_monotonic(2, 1+n, 1+2*n, 1+n);
    nat_multiplication_monotonic(n, 2*(1+n), (1+2*n)*(1+n));
    multiplication_associative(n, 1+n, 1+2*n);
    assert (1+2*n)*(1+n) == (1+n)*(1+2*n);
    assert n*((1+n)*(1+2*n)) == (n*(1+n))*(1+2*n);
  }
  assert bound <= 4*NatPower(n+1, 3) by {
    assert {:fuel NatPower, 4} NatPower(n+1, 3) == (n+1)*(n+1)*(n+1);
    nonnegative_product_monotonic(n, 1+n, n+1, n+1);
    nonnegative_product_monotonic(n*(1+n), 1+2*n, (n+1)*(n+1), 2*(n+1));
  }
  budget_operation_polynomial(bound);
  polynomial_size_substitution(n, bound, BudgetOperation(bound), 4, 3, 4, 3);
  assert {:fuel NatPower, 4} 4*NatPower(5, 3) == 500;
}

lemma relabel_phase_polynomials(n:nat)
  requires 1 <= n
  ensures BudgetNumberSetsPhase(n) <= 3000*NatPower(n+1, 10)
  ensures BudgetRelabelSetSetPhase(n) <= 3500*NatPower(n+1, 10)
  ensures BudgetRelabelSetSetSetPhase(n) <= 6500*NatPower(n+1, 11)
  ensures BudgetRelabelCandidateTablePhase(n) <= 7500*NatPower(n+1, 11)
{
  reveal BudgetRelabelSetSetSetStep(), BudgetRelabelCandidateTableStep();
  relabel_bounds(n);
  var step := BudgetRelabelStep(n);
  polynomial_product_bound(n, n, 4*step, 1, 2000, 1, 9);
  polynomial_sum_bound(n, 2*step, n*(4*step), 1000, 2000, 9, 10, 10);
  polynomial_product_bound(n, n, 5*step, 1, 2500, 1, 9);
  polynomial_sum_bound(n, 2*step, n*(5*step), 1000, 2500, 9, 10, 10);
  polynomial_sum_bound(n, 4*step, BudgetRelabelSetSetPhase(n), 2000, 3500, 9, 10, 10);
  polynomial_product_bound(n, n, BudgetRelabelSetSetSetStep(n), 1, 5500, 1, 10);
  polynomial_sum_bound(n, 2*step, n*BudgetRelabelSetSetSetStep(n), 1000, 5500, 9, 11, 11);
  polynomial_product_bound(n, n, 6*step, 1, 3000, 1, 9);
  polynomial_sum_bound(n, 2*step, n*(6*step), 1000, 3000, 9, 10, 10);
  polynomial_sum_bound(n, 5*step, BudgetRelabelAnswersPhase(n), 2500, 4000, 9, 10, 10);
  polynomial_product_bound(n, n, BudgetRelabelCandidateTableStep(n), 1, 6500, 1, 10);
  polynomial_sum_bound(n, 2*step, n*BudgetRelabelCandidateTableStep(n), 1000, 6500, 9, 11, 11);
}

lemma relabel_set_system_is_polynomial()
  ensures HasPolynomialBound(BudgetRelabelSetSystem, RelabelSetSystemBudgetCoefficient, 44)
  ensures HasPolynomialBound(BudgetRelabelSetSystemOutputSize, RelabelSetSystemOutputSizeCoefficient, 12)
  ensures IsPolynomial(BudgetRelabelSetSystem) && IsPolynomial(BudgetRelabelSetSystemOutputSize)
  ensures IsMonotonic(BudgetRelabelSetSystem) && IsMonotonic(BudgetRelabelSetSystemOutputSize)
{
  polynomial_witness(BudgetRelabelSetSystem, RelabelSetSystemBudgetCoefficient, 44);
  polynomial_witness(BudgetRelabelSetSystemOutputSize, RelabelSetSystemOutputSizeCoefficient, 12);
  power_budget_is_monotonic(BudgetRelabelSetSystem, RelabelSetSystemBudgetCoefficient, 44);
  power_budget_is_monotonic(BudgetRelabelSetSystemOutputSize, RelabelSetSystemOutputSizeCoefficient, 12);
}

lemma relabel_set_system_input_bound<T>(instance:SetSystemSetInstance<T>, weight:T -> nat)
  ensures BudgetRelabelSetSystemPhase(instance.SizeBound(weight)) <= BudgetRelabelSetSystem(instance.Size(weight))
{
  var n := instance.SizeBound(weight);
  set_system_set_instance_size_bound_polynomial(instance, weight);
  relabel_phase_polynomials(n);
  polynomial_sum_bound(n, BudgetNumberSetsPhase(n), BudgetRelabelSetSetPhase(n), 3000, 3500, 10, 10, 10);
  polynomial_sum_bound(n, BudgetNumberSetsPhase(n)+BudgetRelabelSetSetPhase(n),
    BudgetRelabelSetSetSetPhase(n), 6500, 6500, 10, 11, 11);
  polynomial_size_substitution(instance.Size(weight), n, BudgetRelabelSetSystemPhase(n), 18, 4, 13000, 11);
}

lemma relabel_set_system_output_size_bound<T>(
    instance:SetSystemSetInstance<T>, output:SetSystemInstance<nat>, weight:T -> nat)
  requires output.universe.SizeBound(NatBits) <= RelabelSizeBound(instance.SizeBound(weight))
  requires output.sets.SizeBound(NatBits) <= RelabelSizeBound(instance.SizeBound(weight))
  requires output.k == instance.k
  ensures output.Size(NatBits) <= BudgetRelabelSetSystemOutputSize(instance.Size(weight))
{
  var n := instance.SizeBound(weight);
  set_system_set_instance_size_bound_polynomial(instance, weight);
  relabel_bounds(n);
  assert 1+NatBits(output.k) <= n by { reveal instance.SizeBound(); }
  weighted_monomial_bound(1+NatBits(output.k), n, 1, 3, 1);
  var setsSize := output.universe.Size(NatBits)+output.sets.Size(NatBits);
  polynomial_sum_bound(n, output.universe.Size(NatBits), output.sets.Size(NatBits), 4, 4, 3, 3, 3);
  polynomial_sum_bound(n, setsSize, 1+NatBits(output.k), 8, 1, 3, 3, 3);
  polynomial_size_substitution(instance.Size(weight), n, output.Size(NatBits), 18, 4, 9, 3);
}

ghost function BudgetRelabelSetSystemPhase(n:nat):nat
{ BudgetNumberSetsPhase(n) + BudgetRelabelSetSetPhase(n) + BudgetRelabelSetSetSetPhase(n) }

ghost function BudgetRelabelSetSystem(n:nat):nat
{ RelabelSetSystemBudgetCoefficient*NatPower(n+1, 44) }

ghost function BudgetRelabelSetSystemOutputSize(n:nat):nat
{ RelabelSetSystemOutputSizeCoefficient*NatPower(n+1, 12) }

ghost const RelabelSetSystemBudgetCoefficient:nat := 13000*NatPower(19, 11)
ghost const RelabelSetSystemOutputSizeCoefficient:nat := 9*NatPower(19, 3)
