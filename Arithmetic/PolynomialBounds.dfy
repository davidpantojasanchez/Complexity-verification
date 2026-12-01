include "Arithmetic.dfy"

// The coefficient and degree are fixed before quantifying over all sizes.
ghost predicate HasPolynomialBound(value:nat -> nat, coefficient:nat, degree:nat)
{
  coefficient > 0 &&
  forall n:nat :: value(n) <= coefficient * NatPower(n+1, degree)
}

ghost predicate {:opaque} IsPolynomial(value:nat -> nat)
{
  exists coefficient:nat, degree:nat :: HasPolynomialBound(value, coefficient, degree)
}

lemma polynomial_witness(value:nat -> nat, coefficient:nat, degree:nat)
  requires HasPolynomialBound(value, coefficient, degree)
  ensures IsPolynomial(value)
{
  reveal IsPolynomial();
}

ghost function ShortCertificateTimeCoefficient(
    verifyCoefficient:nat, verifyDegree:nat, certificateCoefficient:nat):nat
{
  verifyCoefficient * NatPower(certificateCoefficient + 2, verifyDegree)
}

ghost function ShortCertificateTimeDegree(verifyDegree:nat, certificateDegree:nat):nat
{
  (if certificateDegree == 0 then 1 else certificateDegree) * verifyDegree
}

ghost function ShortCertificateTimeBound(
    n:nat, verifyCoefficient:nat, verifyDegree:nat,
    certificateCoefficient:nat, certificateDegree:nat):nat
{
  ShortCertificateTimeCoefficient(verifyCoefficient, verifyDegree, certificateCoefficient) *
    NatPower(n + 1, ShortCertificateTimeDegree(verifyDegree, certificateDegree))
}

lemma polynomial_bound_at(value:nat -> nat, coefficient:nat, degree:nat, n:nat)
  requires HasPolynomialBound(value, coefficient, degree)
  ensures value(n) <= coefficient * NatPower(n + 1, degree)
{}

lemma short_certificate_time_scalar_bound(
    verifyValue:nat, verifyCoefficient:nat, verifyDegree:nat,
    certificateCoefficient:nat, certificateDegree:nat,
    instanceSize:nat, certificateSize:nat)
  requires certificateSize <= certificateCoefficient * NatPower(instanceSize + 1, certificateDegree)
  requires verifyValue <= verifyCoefficient * NatPower(instanceSize + certificateSize + 1, verifyDegree)
  ensures verifyValue <=
    ShortCertificateTimeBound(instanceSize, verifyCoefficient, verifyDegree,
      certificateCoefficient, certificateDegree)
{
  var input := instanceSize + certificateSize;
  var certDegree := if certificateDegree == 0 then 1 else certificateDegree;
  var basePower := NatPower(instanceSize + 1, certDegree);
  polynomial_degree_weaken(instanceSize, certificateSize, certificateCoefficient, certificateDegree, certDegree);
  monomial_bound(instanceSize, instanceSize, 1, certDegree);
  assert instanceSize == NatPower(instanceSize, 1) by {
    assert NatPower(instanceSize, 0) == 1;
  }
  sum_two_scaled_bound(instanceSize, certificateSize, 1, certificateCoefficient, basePower);
  polynomial_size_substitution(
    instanceSize, input, verifyValue,
    1 + certificateCoefficient, certDegree,
    verifyCoefficient, verifyDegree);
  assert (1 + certificateCoefficient) + 1 == certificateCoefficient + 2;
}

// Compose a polynomial verifier budget (in instance + certificate size) with a
// polynomial certificate-size bound to obtain a bound in instance size alone.
lemma short_certificate_time_bound(
    verifyBudget:nat -> nat, certificateBudget:nat -> nat,
    verifyCoefficient:nat, verifyDegree:nat,
    certificateCoefficient:nat, certificateDegree:nat,
    instanceSize:nat, certificateSize:nat)
  requires HasPolynomialBound(verifyBudget, verifyCoefficient, verifyDegree)
  requires HasPolynomialBound(certificateBudget, certificateCoefficient, certificateDegree)
  requires certificateSize <= certificateBudget(instanceSize)
  ensures verifyBudget(instanceSize + certificateSize) <=
    ShortCertificateTimeBound(instanceSize, verifyCoefficient, verifyDegree,
      certificateCoefficient, certificateDegree)
{
  polynomial_bound_at(certificateBudget, certificateCoefficient, certificateDegree, instanceSize);
  polynomial_bound_at(verifyBudget, verifyCoefficient, verifyDegree, instanceSize + certificateSize);
  short_certificate_time_scalar_bound(
    verifyBudget(instanceSize + certificateSize),
    verifyCoefficient, verifyDegree,
    certificateCoefficient, certificateDegree,
    instanceSize, certificateSize);
}

lemma short_certificate_time_is_polynomial(
    shortBudget:nat -> nat,
    verifyCoefficient:nat, verifyDegree:nat,
    certificateCoefficient:nat, certificateDegree:nat)
  requires verifyCoefficient > 0
  requires forall n:nat :: shortBudget(n) <= ShortCertificateTimeBound(
    n, verifyCoefficient, verifyDegree, certificateCoefficient, certificateDegree)
  ensures HasPolynomialBound(shortBudget,
    ShortCertificateTimeCoefficient(verifyCoefficient, verifyDegree, certificateCoefficient),
    ShortCertificateTimeDegree(verifyDegree, certificateDegree))
  ensures IsPolynomial(shortBudget)
{
  var coeff := ShortCertificateTimeCoefficient(verifyCoefficient, verifyDegree, certificateCoefficient);
  var deg := ShortCertificateTimeDegree(verifyDegree, certificateDegree);
  monomial_bound(0, certificateCoefficient + 1, 0, verifyDegree);
  assert 1 <= NatPower(certificateCoefficient + 2, verifyDegree);
  assert coeff > 0;
  polynomial_witness(shortBudget, coeff, deg);
}

// Every lower monomial fits the same envelope, including n=0 and degree=0.
lemma monomial_bound(n:nat, bound:nat, exponent:nat, degree:nat)
  requires n <= bound
  requires exponent <= degree
  ensures NatPower(n, exponent) <= NatPower(bound+1, degree)
  ensures 1 <= NatPower(bound+1, degree)
  decreases degree
{
  if degree > 0 {
    if exponent > 0 {
      monomial_bound(n, bound, exponent-1, degree-1);
      nonnegative_product_monotonic(n, NatPower(n, exponent-1), bound+1, NatPower(bound+1, degree-1));
    } else {
      monomial_bound(n, bound, 0, degree-1);
    }
  }
}

// Bound a complete term, keeping its coefficient explicit at the call site.
lemma weighted_monomial_bound(n:nat, bound:nat, exponent:nat, degree:nat, coefficient:nat)
  requires n <= bound
  requires exponent <= degree
  ensures coefficient * NatPower(n, exponent) <= coefficient * NatPower(bound+1, degree)
{
  monomial_bound(n, bound, exponent, degree);
  nat_multiplication_monotonic(coefficient, NatPower(n, exponent), NatPower(bound+1, degree));
}

lemma polynomial_product_bound(n:nat, x:nat, y:nat, cx:nat, cy:nat, dx:nat, dy:nat)
  requires x <= cx*NatPower(n+1, dx) && y <= cy*NatPower(n+1, dy)
  ensures x*y <= (cx*cy)*NatPower(n+1, dx+dy)
{
  var px := NatPower(n+1, dx);
  var py := NatPower(n+1, dy);
  nonnegative_product_monotonic(x, y, cx*px, cy*py);
  power_product(n+1, dx, dy);
  calc {
    x*y;
    <= (cx*px)*(cy*py);
    == (cx*cy)*(px*py);
    == (cx*cy)*NatPower(n+1, dx+dy);
  }
}

lemma polynomial_degree_weaken(n:nat, value:nat, coefficient:nat, degree:nat, larger:nat)
  requires value <= coefficient*NatPower(n+1, degree) && degree <= larger
  ensures value <= coefficient*NatPower(n+1, larger)
{
  power_product(n+1, degree, larger-degree);
  assert NatPower(n+1, degree) <= NatPower(n+1, larger);
  nat_multiplication_monotonic(coefficient, NatPower(n+1, degree), NatPower(n+1, larger));
}

lemma sum_two_scaled_bound(x:nat, y:nat, cx:nat, cy:nat, power:nat)
  requires x <= cx*power && y <= cy*power
  ensures x+y <= (cx+cy)*power
{}

lemma polynomial_base_monotonic(lower:nat, upper:nat, degree:nat)
  requires lower <= upper
  ensures NatPower(lower, degree) <= NatPower(upper, degree)
  decreases degree
{
  if degree > 0 {
    polynomial_base_monotonic(lower, upper, degree-1);
    nonnegative_product_monotonic(lower, NatPower(lower, degree-1), upper, NatPower(upper, degree-1));
  }
}

lemma polynomial_power_bound(n:nat, value:nat, coefficient:nat, degree:nat, exponent:nat)
  requires value <= coefficient*NatPower(n+1, degree)
  ensures NatPower(value, exponent) <= NatPower(coefficient, exponent)*NatPower(n+1, degree*exponent)
  decreases exponent
{
  if exponent > 0 {
    polynomial_power_bound(n, value, coefficient, degree, exponent-1);
    polynomial_product_bound(n, value, NatPower(value, exponent-1),
      coefficient, NatPower(coefficient, exponent-1), degree, degree*(exponent-1));
  }
}

// Connect a convenient phase-size envelope to the explicit input size without
// identifying either with an external encoded string.
lemma polynomial_size_substitution(inputSize:nat, phaseSize:nat, value:nat, phaseCoefficient:nat, phaseDegree:nat, valueCoefficient:nat, valueDegree:nat)
  requires phaseSize <= phaseCoefficient*NatPower(inputSize+1, phaseDegree)
  requires value <= valueCoefficient*NatPower(phaseSize+1, valueDegree)
  ensures value <= valueCoefficient*NatPower(phaseCoefficient+1, valueDegree)*NatPower(inputSize+1, phaseDegree*valueDegree)
{
  assert phaseSize+1 <= (phaseCoefficient+1)*NatPower(inputSize+1, phaseDegree);
  polynomial_power_bound(inputSize, phaseSize+1, phaseCoefficient+1, phaseDegree, valueDegree);
  nat_multiplication_monotonic(valueCoefficient, NatPower(phaseSize+1, valueDegree),
    NatPower(phaseCoefficient+1, valueDegree)*NatPower(inputSize+1, phaseDegree*valueDegree));
  multiplication_associative(valueCoefficient, NatPower(phaseCoefficient+1, valueDegree), NatPower(inputSize+1, phaseDegree*valueDegree));
}

// Compose scalar budgets of different degrees without expanding their formulas.
lemma polynomial_sum_bound(n:nat, x:nat, y:nat, cx:nat, cy:nat,
    dx:nat, dy:nat, degree:nat)
  requires x <= cx*NatPower(n+1, dx) && y <= cy*NatPower(n+1, dy)
  requires dx <= degree && dy <= degree
  ensures x+y <= (cx+cy)*NatPower(n+1, degree)
{
  polynomial_degree_weaken(n, x, cx, dx, degree);
  polynomial_degree_weaken(n, y, cy, dy, degree);
  sum_two_scaled_bound(x, y, cx, cy, NatPower(n+1, degree));
}

// Monotonicity and closure of monotonic polynomial budgets under composition and sum.
ghost predicate {:opaque} IsMonotonic(value:nat -> nat)
{
  forall a:nat, b:nat :: a <= b ==> value(a) <= value(b)
}

lemma monotonic_apply(value:nat -> nat, lower:nat, upper:nat)
  requires IsMonotonic(value)
  requires lower <= upper
  ensures value(lower) <= value(upper)
{
  reveal IsMonotonic();
}

lemma power_budget_is_monotonic(value:nat -> nat, coefficient:nat, degree:nat)
  requires forall n:nat :: value(n) == coefficient * NatPower(n + 1, degree)
  ensures IsMonotonic(value)
{
  reveal IsMonotonic();
  forall a:nat, b:nat | a <= b
    ensures value(a) <= value(b)
  {
    polynomial_base_monotonic(a + 1, b + 1, degree);
    nat_multiplication_monotonic(coefficient, NatPower(a + 1, degree), NatPower(b + 1, degree));
  }
}

lemma compose_polynomial_monotonic(composed:nat -> nat, outer:nat -> nat, inner:nat -> nat)
  requires IsPolynomial(outer) && IsMonotonic(outer)
  requires IsPolynomial(inner) && IsMonotonic(inner)
  requires forall n:nat :: composed(n) == outer(inner(n))
  ensures IsPolynomial(composed)
  ensures IsMonotonic(composed)
{
  reveal IsPolynomial(), IsMonotonic();
  var cOuter:nat, dOuter:nat :| HasPolynomialBound(outer, cOuter, dOuter);
  var cInner:nat, dInner:nat :| HasPolynomialBound(inner, cInner, dInner);
  var coeff := cOuter * NatPower(cInner + 1, dOuter);
  var deg := dInner * dOuter;
  monomial_bound(0, cInner, 0, dOuter);
  assert coeff > 0;
  forall n:nat
    ensures composed(n) <= coeff * NatPower(n + 1, deg)
  {
    polynomial_bound_at(inner, cInner, dInner, n);
    polynomial_bound_at(outer, cOuter, dOuter, inner(n));
    polynomial_size_substitution(n, inner(n), outer(inner(n)), cInner, dInner, cOuter, dOuter);
  }
  assert HasPolynomialBound(composed, coeff, deg);
}

lemma sum_polynomial_monotonic(total:nat -> nat, first:nat -> nat, second:nat -> nat)
  requires IsPolynomial(first) && IsMonotonic(first)
  requires IsPolynomial(second) && IsMonotonic(second)
  requires forall n:nat :: total(n) == first(n) + second(n)
  ensures IsPolynomial(total)
  ensures IsMonotonic(total)
{
  reveal IsPolynomial(), IsMonotonic();
  var c1:nat, d1:nat :| HasPolynomialBound(first, c1, d1);
  var c2:nat, d2:nat :| HasPolynomialBound(second, c2, d2);
  var deg := if d1 <= d2 then d2 else d1;
  forall n:nat
    ensures total(n) <= (c1 + c2) * NatPower(n + 1, deg)
  {
    polynomial_bound_at(first, c1, d1, n);
    polynomial_bound_at(second, c2, d2, n);
    polynomial_sum_bound(n, first(n), second(n), c1, c2, d1, d2, deg);
  }
  assert HasPolynomialBound(total, c1 + c2, deg);
}
