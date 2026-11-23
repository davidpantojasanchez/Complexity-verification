include "../Arithmetic/PolynomialBounds.dfy"

// Cost of traversal, comparison and construction, weighted by the sizes involved.
ghost function {:opaque} CostRepresentation(work:nat, size:nat, operandSize:nat := 0):(cost:nat)
  ensures work <= cost
  ensures work > 0 ==> size+operandSize < cost
{
  var width := 1+size+operandSize;
  var charge := work*width*width;
  assert work <= charge && (work > 0 ==> size+operandSize < charge) by {
    nat_multiplication_monotonic(work, 1, width);
    nat_multiplication_monotonic(work*width, 1, width);
    if work > 0 {
      nonnegative_product_monotonic(1, 1, work, width);
      nat_multiplication_monotonic(width, 1, work*width);
    }
  }
  charge
}

// Upper bound for representation size: one outer header plus a width for each position in the volume.
ghost function RepresentationSizeBound(volume:nat, width:nat):(size:nat)
  requires 1 <= width
  ensures 1 <= size
{ 1+volume*width }

// Volume bound for one level of a collection. A flat collection has childVolume zero.
// The count and child volume are bounded independently; their maxima need not occur together.
ghost function StructuralVolumeBound(count:nat, childVolume:nat):nat
{ count*(1+childVolume) }

// Size reserved for an entry header and its atomic fields. For a nested entry,
// this includes the child header; its contents are covered by the child volume.
ghost function SetEntryWidth(bits:nat):nat { 1+bits }
ghost function MapEntryWidth(bits:nat):nat { 1+2*bits }

// Weights determine representation sizes; bound is used only for cost proofs.
datatype SetContext<!E> = BitSetCost(ghost weight:E -> nat, ghost bound:nat := 0)

datatype MapContext<!K,!V> = BitMapCost(ghost keyWeight:K -> nat, ghost valueWeight:V -> nat, ghost bound:nat := 0)

// Weights for the atomic key, inner value and outer value of a nested map.
datatype NestedMapContext<!K,!V,!W> = BitNestedMapCost(ghost keyWeight:K -> nat, ghost innerValueWeight:V -> nat, ghost valueWeight:W -> nat, ghost bound:nat := 0)

// Contexts for compound keys retain the relevant weights and the same proof bound.
ghost function MapKeyContext<K,V>(context:MapContext<K,V>):SetContext<K>
{ BitSetCost(context.keyWeight, context.bound) }

ghost function NestedMapKeyContext<K,V,W>(context:NestedMapContext<K,V,W>):MapContext<K,V>
{ BitMapCost(context.keyWeight, context.innerValueWeight, context.bound) }

// Shared budget for a collection step, a factory call or linear arithmetic.
ghost function {:opaque} BudgetPrimitiveStep(n:nat):(budget:nat)
  ensures CostRepresentation(n+1, n, n) <= budget
  ensures CostRepresentation(1, 1) <= budget
  ensures 4*n+3 <= budget
{
  var collectionBudget := CostRepresentation(n+1, n, n);
  var factoryCost := CostRepresentation(1, 1);
  var maximum := if factoryCost <= collectionBudget then collectionBudget else factoryCost;
  assert 4*n+3 <= maximum by {
    if n == 0 {
      reveal CostRepresentation();
      assert collectionBudget == 1 && factoryCost == 4;
    } else {
      cost_representation_monotonic(n+1, 1, 1, n+1, n, n);
      assert CostRepresentation(n+1, 1, 1) == 9*(n+1) by { reveal CostRepresentation(); }
    }
  }
  maximum
}

// Increasing the work or either size cannot decrease the representation cost.
lemma cost_representation_monotonic(work:nat, size:nat, operandSize:nat,
    workBound:nat, sizeBound:nat, operandBound:nat)
  requires work <= workBound && size <= sizeBound && operandSize <= operandBound
  ensures CostRepresentation(work, size, operandSize) <= CostRepresentation(workBound, sizeBound, operandBound)
{
  reveal CostRepresentation();
  nonnegative_product_monotonic(work, 1+size+operandSize, workBound, 1+sizeBound+operandBound);
  nonnegative_product_monotonic(work*(1+size+operandSize), 1+size+operandSize,
    workBound*(1+sizeBound+operandBound), 1+sizeBound+operandBound);
}

// A collection step fits the shared budget when its work and sizes fit the given bound.
lemma collection_step_bound(work:nat, size:nat, operandSize:nat, bound:nat)
  ensures work <= bound+1 && size <= bound && operandSize <= bound
    ==> CostRepresentation(work, size, operandSize) <= BudgetPrimitiveStep(bound)
{
  if work <= bound+1 && size <= bound && operandSize <= bound {
    cost_representation_monotonic(work, size, operandSize, bound+1, bound, bound);
  }
}

// Polynomial work and bounded sizes give a polynomial representation cost.
lemma cost_representation_polynomial(work:nat, size:nat, operandSize:nat,
    n:nat, coefficient:nat, degree:nat)
  requires work <= coefficient*NatPower(n+1, degree)
  requires size <= n && operandSize <= n
  ensures CostRepresentation(work, size, operandSize) <=
          4*coefficient*NatPower(n+1, degree+2)
{
  reveal CostRepresentation();
  var width := 1+size+operandSize;
  polynomial_product_bound(n, width, width, 2, 2, 1, 1);
  polynomial_product_bound(n, work, width*width, coefficient, 4, degree, 2);
}

// The shared budget is cubic in its bound.
lemma budget_primitive_step_polynomial(n:nat)
  ensures BudgetPrimitiveStep(n) <= 4*NatPower(n+1, 3)
{
  reveal BudgetPrimitiveStep();
  cost_representation_polynomial(n+1, n, n, n, 1, 1);
  assert CostRepresentation(1, 1) == 4 by { reveal CostRepresentation(); }
}

// Bound all costs using independent bounds on work, receiver size and total operand size.
// Ordinary collection steps use the conditional budget provided by Cost.
lemma cost_representation_uniform_bound(workBound:nat, sizeBound:nat, operandBound:nat)
  ensures forall work:nat, size:nat, operand:nat |
    work <= workBound && size <= sizeBound && operand <= operandBound ::
      CostRepresentation(work, size, operand) <= CostRepresentation(workBound, sizeBound, operandBound)
{
  forall work:nat, size:nat, operand:nat |
    work <= workBound && size <= sizeBound && operand <= operandBound
    ensures CostRepresentation(work, size, operand) <= CostRepresentation(workBound, sizeBound, operandBound)
  { cost_representation_monotonic(work, size, operand, workBound, sizeBound, operandBound); }
}
