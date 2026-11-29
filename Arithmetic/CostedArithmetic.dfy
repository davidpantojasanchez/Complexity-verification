include "Rationals.dfy"

// Native-value arithmetic with explicit length-sensitive accounting. These
// budgets model elementary binary algorithms; the native operators below are
// not yet a verified implementation of those algorithms or a runtime bound.
// The counters and length measurements are ghost.

method AddNat(left:nat, right:nat, ghost counter_in:nat)
    returns (result:nat, ghost counter:nat)
  ensures result == left + right
  ensures NatBits(result) <=
    1 + (if NatBits(left) < NatBits(right)
         then NatBits(right) else NatBits(left))
  ensures counter == counter_in + CostAddNat(left, right)
{
  result := left + right;
  counter := counter_in + CostAddNat(left, right);
  nat_bits_add(left, right);
}

method MultiplyNat(left:nat, right:nat, ghost counter_in:nat)
    returns (result:nat, ghost counter:nat)
  ensures result == left * right
  ensures NatBits(result) <= NatBits(left) + NatBits(right)
  ensures counter == counter_in + CostMultiplyNat(left, right)
{
  result := left * right;
  counter := counter_in + CostMultiplyNat(left, right);
  nat_bits_multiply(left, right);
}

method SubtractNat(left:nat, right:nat, ghost counter_in:nat)
    returns (result:nat, ghost counter:nat)
  requires right <= left
  ensures result == left - right
  ensures NatBits(result) <= NatBits(left)
  ensures counter == counter_in + CostSubtractNat(left, right)
{
  result := left - right;
  counter := counter_in + CostSubtractNat(left, right);
  nat_bits_monotonic(result, left);
}

method LessEqualNat(left:nat, right:nat, ghost counter_in:nat)
    returns (result:bool, ghost counter:nat)
  ensures result == (left <= right)
  ensures counter == counter_in + CostLessEqualNat(left, right)
{
  result := left <= right;
  counter := counter_in + CostLessEqualNat(left, right);
}

// Compare value with total * threshold in both inclusive directions, using
// integer cross-products; equality makes both results true.
method CompareNatToRational(
    value:nat, total:nat, threshold:Rational, ghost counter_in:nat)
    returns (atMost:bool, atLeast:bool, ghost counter:nat)
  ensures atMost == (threshold.denominator * value <= threshold.numerator * total)
  ensures atLeast == (threshold.numerator * total <= threshold.denominator * value)
  ensures atMost == ((value as real) <= threshold.Model() * (total as real))
  ensures atLeast == (threshold.Model() * (total as real) <= (value as real))
  ensures counter == counter_in + CostCompareNatToRational(value, total, threshold)
{
  var left:nat;
  var right:nat;
  left, counter := MultiplyNat(threshold.denominator, value, counter_in);
  right, counter := MultiplyNat(threshold.numerator, total, counter);
  atMost, counter := LessEqualNat(left, right, counter);
  atLeast, counter := LessEqualNat(right, left, counter);
  nat_rational_comparison(value, total, threshold.numerator, threshold.denominator);
}

// Complexity bounds

ghost function {:opaque} CostAddNat(left:nat, right:nat):(cost:nat)
  ensures cost == 1 + NatBits(left) + NatBits(right)
{ 1 + NatBits(left) + NatBits(right) }

ghost function {:opaque} CostMultiplyNat(left:nat, right:nat):(cost:nat)
  ensures cost == 1 + NatBits(left) * NatBits(right)
{ 1 + NatBits(left) * NatBits(right) }

ghost function {:opaque} CostSubtractNat(left:nat, right:nat):(cost:nat)
  ensures cost == 1 + NatBits(left) + NatBits(right)
{ 1 + NatBits(left) + NatBits(right) }

ghost function {:opaque} CostLessEqualNat(left:nat, right:nat):(cost:nat)
  ensures cost == 1 + NatBits(left) + NatBits(right)
{ 1 + NatBits(left) + NatBits(right) }

ghost function CostCompareNatToRational(value:nat, total:nat, threshold:Rational):nat
{
  CostMultiplyNat(threshold.denominator, value) +
  CostMultiplyNat(threshold.numerator, total) +
  2 * CostLessEqualNat(threshold.denominator * value, threshold.numerator * total)
}

// A shared envelope when all numeric operands have a common value bound.
// Its dependence on that bound is through binary length only.

ghost function {:opaque} BudgetNatArithmetic(maximum:nat):(budget:nat)
  ensures budget == 1+2*NatBits(maximum)+NatBits(maximum)*NatBits(maximum)
  ensures forall left:nat, right:nat | left <= maximum && right <= maximum :: CostAddNat(left, right) <= budget
  ensures forall left:nat, right:nat | left <= maximum && right <= maximum :: CostSubtractNat(left, right) <= budget
  ensures forall left:nat, right:nat | left <= maximum && right <= maximum :: CostMultiplyNat(left, right) <= budget
  ensures forall left:nat, right:nat | left <= maximum && right <= maximum :: CostLessEqualNat(left, right) <= budget
{
  var bound := 1 + 2*NatBits(maximum) + NatBits(maximum)*NatBits(maximum);
  nat_arithmetic_uniform_bound(maximum, bound);
  bound
}

// Independent length bounds for populations and the stored threshold fields.
lemma {:induction false} cost_compare_nat_to_rational_bound(
    value:nat, total:nat, threshold:Rational, populationBits:nat, thresholdBits:nat)
  requires NatBits(value) <= populationBits && NatBits(total) <= populationBits
  requires NatBits(threshold.numerator) <= thresholdBits
  requires NatBits(threshold.denominator) <= thresholdBits
  ensures CostCompareNatToRational(value, total, threshold) <=
    4 + 2 * populationBits * thresholdBits + 4 * (populationBits + thresholdBits)
{
  nat_bits_multiply(threshold.denominator, value);
  nat_bits_multiply(threshold.numerator, total);
  nonnegative_product_monotonic(
    NatBits(threshold.denominator), NatBits(value), thresholdBits, populationBits);
  nonnegative_product_monotonic(
    NatBits(threshold.numerator), NatBits(total), thresholdBits, populationBits);
  calc {
    CostCompareNatToRational(value, total, threshold);
    == CostMultiplyNat(threshold.denominator, value) +
       CostMultiplyNat(threshold.numerator, total) +
       2 * CostLessEqualNat(threshold.denominator * value, threshold.numerator * total);
    <= (1 + populationBits * thresholdBits) + (1 + populationBits * thresholdBits) +
       2 * (1 + 2 * (populationBits + thresholdBits));
    == 4 + 2 * populationBits * thresholdBits + 4 * (populationBits + thresholdBits);
  }
}

lemma nat_arithmetic_uniform_bound(maximum:nat, bound:nat)
  requires bound == 1 + 2*NatBits(maximum) + NatBits(maximum)*NatBits(maximum)
  ensures forall left:nat, right:nat | left <= maximum && right <= maximum :: CostAddNat(left, right) <= bound
  ensures forall left:nat, right:nat | left <= maximum && right <= maximum :: CostSubtractNat(left, right) <= bound
  ensures forall left:nat, right:nat | left <= maximum && right <= maximum :: CostMultiplyNat(left, right) <= bound
  ensures forall left:nat, right:nat | left <= maximum && right <= maximum :: CostLessEqualNat(left, right) <= bound
{
  forall left:nat, right:nat | left <= maximum && right <= maximum
    ensures CostAddNat(left, right) <= bound
    ensures CostSubtractNat(left, right) <= bound
    ensures CostMultiplyNat(left, right) <= bound
    ensures CostLessEqualNat(left, right) <= bound
  {
    nat_bits_monotonic(left, maximum);
    nat_bits_monotonic(right, maximum);
    nonnegative_product_monotonic(NatBits(left), NatBits(right), NatBits(maximum), NatBits(maximum));
  }
}
