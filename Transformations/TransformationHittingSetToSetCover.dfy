include "../Budgets/SetCoverBudgets.dfy"
include "../Problems/SetSystemRepresentation.dfy"
include "../Problems/HittingSet.dfy"
include "../Problems/SetCover.dfy"
include "../Reductions/ReductionHittingSetToSetCover.dfy"
include "../Arithmetic/BitLengths.dfy"
include "../Foundations/CollectionLaws.dfy"
include "../Foundations/LoopCosts.dfy"
include "../Collections/ConcreteSet.dfy"

/*
To prove the NP-hardness of Set Cover, we have:
(1) Mathematically reduced the known NP-hard problem Hitting Set to Set Cover.
(2) Demonstrated that the transformation used in the reduction is polynomial.
(3) Demonstrated that the result of the transformation is polynomial.
Note that one could argue that (3) is redundant because (2) implies (3).
Still, we have chosen to prove (3) independently for completeness.
(1) is proven in ReductionHittingSetToSetCover.dfy.
(2) is partly* proven with TransformHittingSetToSetCover, which implements the defined
mathematical reduction in a time bounded by BudgetTransformHittingSetToSetCover.
(3) is partly* proven with TransformHittingSetToSetCover, which bounds the size of the
resulting problem with BudgetHittingSetToSetCoverOutputSize.
*Similarly to the rest of the polynomiality proofs, these bounding functions are
proven polynomial in SetCoverBudgets.dfy.
*/

// Transformation method that implements the mathematical reduction defined in ReductionHittingSetToSetCover.dfy.
method {:isolate_assertions} TransformHittingSetToSetCover<T(!new)>(instance:SetSystemInstance<T>, ghost weight:T -> nat)
    returns (r:SetCoverSetInstance<T>, ghost counter:nat)
  // Representation in
  requires instance.universe.DefaultUniverse() && instance.sets.DefaultUniverse()
  // State in
  requires HittingSetValidInstance(instance.Model())
  // Representation out
  ensures r.universe.Valid() && r.sets.Valid()
  ensures r.Size(weight) <= BudgetHittingSetToSetCoverOutputSize(instance.Size(weight))
  // State out
  ensures r.Model() == HittingSetToSetCover(instance.Model())
  ensures SetCoverValidInstance(r.Model())
  // Cost
  ensures 0 < counter <= BudgetTransformHittingSetToSetCover(instance.Size(weight))
{
  var U, S, k := instance.universe, instance.sets, instance.k;
  transform_hitting_set_to_set_cover_input_bound(instance, weight);
  ghost var n := instance.SizeBound(weight);
  ghost var size := HittingSetConstructionSizeBound(n);
  ghost var primitiveBudget := BudgetOperation(size);
  ghost var context := SetContext(weight, size);
  var emptySet:Set<T>; emptySet, counter := NewSet();
  assert counter <= primitiveBudget;
  var containsEmpty:bool; containsEmpty, counter := S.Contains(emptySet, counter, context);
  assert counter <= 2*primitiveBudget;
  // An empty source member makes the Hitting Set instance negative.
  if (containsEmpty) {
    ghost var coverUniverse := (set s | s in S.Model() :: {s});
    var coverSets:SetSetSet<T>; coverSets, counter := NewSetSetSet(counter, universe := coverUniverse);
    assert |coverUniverse| == S.Cardinality() by {
      var singleton := (s:set<T>) => {s};
      assert coverUniverse == Image_set(S.Model(), singleton);
      injective_image_cardinality_set(S.Model(), singleton);
    }
    hitting_set_output_size_bound(S, coverSets, weight, n);
    var remainingS:SetSet<T> := S;
    var remainingSEmpty:bool; remainingSEmpty, counter := remainingS.IsEmpty(counter, context);

    ghost var loopBase := 4*primitiveBudget;
    linear_loop_budget_zero(loopBase, BudgetAddSingletonSourceSet(size));
    while (!remainingSEmpty)
      // Progress
      decreases remainingS.Cardinality()
      invariant remainingSEmpty == (remainingS.Model() == {})
      // Representation
      invariant coverSets.USizeBound(weight) <= size
      invariant coverSets.Valid()
      invariant remainingS.Within(S)
      // State
      invariant coverSets.Universe() == coverUniverse
      invariant coverSets.Model() == (set s | s in (S.Model() - remainingS.Model()) :: {s})
      // Cost
      invariant 0 < counter
      invariant counter <= LinearLoopBudget(loopBase, BudgetAddSingletonSourceSet(size), S.Cardinality() - remainingS.Cardinality())
    {
      linear_loop_budget_step(loopBase, BudgetAddSingletonSourceSet(size), S.Cardinality() - remainingS.Cardinality());
      remainingS, coverSets, remainingSEmpty, counter := AddSingletonSourceSet(S, remainingS, coverSets, weight, counter, size);
    }

    linear_loop_budget_bound(loopBase, BudgetAddSingletonSourceSet(size), S.Cardinality() - remainingS.Cardinality(), n);
    assert coverSets.Model() == (set s | s in S.Model() :: {s});
    nat_bits_monotonic(0, k);
    r := SetCoverSetInstance(S, coverSets, 0);
    transform_hitting_set_to_set_cover_output_size_bound(instance, r, weight);
    return r, counter;
  }
  ghost var coverUniverse := (set u | u in U.Model() :: IncidentSets(S.Model(), u));
  var coverSets:SetSetSet<T>; coverSets, counter := NewSetSetSet(counter, universe := coverUniverse);
  incidence_cardinality_bound_setsetset(S.Model(), U.Model(), coverSets.Universe());
  hitting_set_output_size_bound(S, coverSets, weight, n);
  var remainingU:Set<T> := U;
  var remainingUEmpty:bool; remainingUEmpty, counter := remainingU.IsEmpty(counter, context);
  ghost var loopBase := 4*primitiveBudget;
  assert counter <= loopBase;
  linear_loop_budget_zero(loopBase, BudgetBuildIncidenceSet(n));
  while (!remainingUEmpty)
    // Progress
    decreases remainingU.Cardinality()
    invariant remainingUEmpty == (remainingU.Model() == {})
    // Representation
    invariant coverSets.USizeBound(weight) <= size
    invariant coverSets.Valid()
    invariant remainingU.Within(U)
    // State
    invariant coverSets.Universe() == coverUniverse
    invariant coverSets.Model() == (set u | u in (U.Model() - remainingU.Model()) :: IncidentSets(S.Model(), u))
    // Cost
    invariant 0 < counter
    invariant counter <= LinearLoopBudget(loopBase, BudgetBuildIncidenceSet(n), U.Cardinality() - remainingU.Cardinality())
  {
    linear_loop_budget_step(loopBase, BudgetBuildIncidenceSet(n), U.Cardinality() - remainingU.Cardinality());
    remainingU, coverSets, remainingUEmpty, counter := BuildIncidenceSet(U, S, remainingU, coverSets, weight, counter, n);
  }

  linear_loop_budget_bound(loopBase, BudgetBuildIncidenceSet(n), U.Cardinality() - remainingU.Cardinality(), n);
  difference_empty_set(U.Model(), remainingU.Model());
  r := SetCoverSetInstance(S, coverSets, k);
  transform_hitting_set_to_set_cover_output_size_bound(instance, r, weight);
  return r, counter;
}

method BuildIncidenceSet<T>(U:Set<T>, S:SetSet<T>, remainingU:Set<T>, coverSets:SetSetSet<T>,
    ghost weight:T -> nat, ghost counter_in:nat, ghost n:nat)
    returns (remainingUOut:Set<T>, coverSetsOut:SetSetSet<T>, remainingUEmpty:bool, ghost counter:nat)
  // Progress in
  requires remainingU.Model() != {}
  // Representation in
  requires U.SizeBound(weight) <= HittingSetConstructionSizeBound(n) && S.SizeBound(weight) <= HittingSetConstructionSizeBound(n)
  requires coverSets.USizeBound(weight) <= HittingSetConstructionSizeBound(n)
  requires S.Cardinality() <= n
  requires S.DefaultUniverse()
  requires coverSets.Valid()
  requires coverSets.Universe() == (set u | u in U.Model() :: IncidentSets(S.Model(), u))
  requires remainingU.Within(U)
  // State in
  requires coverSets.Model() == (set u | u in (U.Model() - remainingU.Model()) :: IncidentSets(S.Model(), u))
  // Progress out
  ensures remainingUEmpty == (remainingUOut.Model() == {})
  ensures remainingUOut.Cardinality() == remainingU.Cardinality() - 1
  // Representation out
  ensures coverSetsOut.Valid()
  ensures coverSetsOut.Universe() == coverSets.Universe()
  ensures coverSetsOut.USizeBound(weight) == coverSets.USizeBound(weight)
  ensures remainingUOut.Within(U)
  // State out
  ensures coverSetsOut.Model() == (set u | u in (U.Model() - remainingUOut.Model()) :: IncidentSets(S.Model(), u))
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetBuildIncidenceSet(n)
{
  ghost var size := HittingSetConstructionSizeBound(n);
  ghost var context := SetContext(weight, size);
  ghost var primitiveBudget := BudgetOperation(size);
  remainingU.within_bound(U, context);
  var element:T; element, counter := remainingU.Pick(counter_in, context);
  remainingUOut, counter := remainingU.Remove(element, counter, context);

  var incidentSets:SetSet<T>; incidentSets, counter := NewSetSet(counter, universe := S.Model());
  reveal incidentSets.UCardinality1();
  var remainingS:SetSet<T> := S;
  var remainingSEmpty:bool; remainingSEmpty, counter := remainingS.IsEmpty(counter, context);
  ghost var loopBase := counter_in + 4*primitiveBudget;
  linear_loop_budget_zero(loopBase, BudgetAddIncidentSourceSet(size));
  while (!remainingSEmpty)
    // Progress
    decreases remainingS.Cardinality()
    invariant remainingSEmpty == (remainingS.Model() == {})
    // Representation
    invariant weight(element) <= size
    invariant remainingS.Within(S)
    invariant incidentSets.Within(S)
    // State
    invariant incidentSets.Model() == IncidentSets(S.Model() - remainingS.Model(), element)
    // Cost
    invariant counter_in < counter
    invariant counter <= LinearLoopBudget(loopBase, BudgetAddIncidentSourceSet(size), S.Cardinality() - remainingS.Cardinality())
  {
    linear_loop_budget_step(loopBase, BudgetAddIncidentSourceSet(size), S.Cardinality() - remainingS.Cardinality());
    remainingS, incidentSets, remainingSEmpty, counter := AddIncidentSourceSet(
      S, remainingS, element, incidentSets, weight, counter, size);
  }
  linear_loop_budget_bound(loopBase, BudgetAddIncidentSourceSet(size), S.Cardinality() - remainingS.Cardinality(), n);
  incidentSets.within_bound(S, context);
  assert incidentSets.Model() in coverSets.Universe() by {
    assert incidentSets.Model() == IncidentSets(S.Model(), element);
    assert element in U.Model();
  }
  coverSetsOut, counter := coverSets.Add(incidentSets, counter, context);
  reveal coverSetsOut.UCardinality1(), coverSetsOut.UCardinality2(), coverSets.UCardinality1(), coverSets.UCardinality2();

  remainingUOut.within_bound(U, context);
  remainingUEmpty, counter := remainingUOut.IsEmpty(counter, context);
  assert coverSetsOut.Model() == (set v | v in (U.Model() - remainingUOut.Model()) :: IncidentSets(S.Model(), v)) by {
    assert (S.Model() - remainingS.Model()) == S.Model();
    assert coverSetsOut.Model() == (set v | v in (U.Model() - remainingU.Model()) + {element} :: IncidentSets(S.Model(), v));
    assert (U.Model() - remainingUOut.Model()) == (U.Model() - remainingU.Model()) + {element};
  }
}

method AddIncidentSourceSet<T>(S:SetSet<T>, remainingS:SetSet<T>, element:T, incidentSets:SetSet<T>,
    ghost weight:T -> nat, ghost counter_in:nat, ghost size:nat)
    returns (remainingSOut:SetSet<T>, incidentSetsOut:SetSet<T>, remainingSEmpty:bool, ghost counter:nat)
  // Progress in
  requires remainingS.Model() != {}
  // Representation in
  requires S.SizeBound(weight) <= size
  requires weight(element) <= size
  requires remainingS.Within(S)
  requires incidentSets.Within(S)
  // State in
  requires incidentSets.Model() == IncidentSets(S.Model() - remainingS.Model(), element)
  // Progress out
  ensures remainingSEmpty == (remainingSOut.Model() == {})
  ensures remainingSOut.Cardinality() == remainingS.Cardinality() - 1
  // Representation out
  ensures remainingSOut.Within(S)
  ensures incidentSetsOut.Within(S)
  // State out
  ensures incidentSetsOut.Model() == IncidentSets(S.Model() - remainingSOut.Model(), element)
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetAddIncidentSourceSet(size)
{
  ghost var context := SetContext(weight, size);
  remainingS.within_bound(S, context);
  incidentSets.within_bound(S, context);
  incidentSetsOut := incidentSets;

  var member:Set<T>; member, counter := remainingS.Pick(counter_in, context);
  remainingSOut, counter := remainingS.Remove(member, counter, context);

  var containsElement:bool;
  containsElement, counter := member.Contains(element, counter, context);
  if (containsElement) {
    incidentSetsOut, counter := incidentSetsOut.Add(member, counter, context);
  }
  remainingSEmpty, counter := remainingSOut.IsEmpty(counter, context);
}

method AddSingletonSourceSet<T>(S:SetSet<T>, remainingS:SetSet<T>, coverSets:SetSetSet<T>,
    ghost weight:T -> nat, ghost counter_in:nat, ghost size:nat)
    returns (remainingSOut:SetSet<T>, coverSetsOut:SetSetSet<T>, remainingSEmpty:bool, ghost counter:nat)
  // Progress in
  requires remainingS.Model() != {}
  // Representation in
  requires S.SizeBound(weight) <= size
  requires coverSets.USizeBound(weight) <= size
  requires coverSets.Valid()
  requires coverSets.Universe() == (set s | s in S.Model() :: {s})
  requires remainingS.Within(S)
  // State in
  requires coverSets.Model() == (set s | s in (S.Model() - remainingS.Model()) :: {s})
  // Progress out
  ensures remainingSEmpty == (remainingSOut.Model() == {})
  ensures remainingSOut.Cardinality() == remainingS.Cardinality() - 1
  // Representation out
  ensures coverSetsOut.Valid()
  ensures coverSetsOut.Universe() == coverSets.Universe()
  ensures coverSetsOut.USizeBound(weight) == coverSets.USizeBound(weight)
  ensures remainingSOut.Within(S)
  // State out
  ensures coverSetsOut.Model() == (set s | s in (S.Model() - remainingSOut.Model()) :: {s})
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetAddSingletonSourceSet(size)
{
  ghost var context := SetContext(weight, size);
  remainingS.within_bound(S, context);
  var member:Set<T>; member, counter := remainingS.Pick(counter_in, context);
  remainingSOut, counter := remainingS.Remove(member, counter, context);
  var singletonSet:SetSet<T>; singletonSet, counter := NewSetSet(counter, universe := S.Model());
  reveal singletonSet.UCardinality1();
  singletonSet, counter := singletonSet.Add(member, counter, context);
  singletonSet.within_bound(S, context);
  coverSetsOut, counter := coverSets.Add(singletonSet, counter, context);
  reveal coverSetsOut.UCardinality1(), coverSetsOut.UCardinality2(), coverSets.UCardinality1(), coverSets.UCardinality2();
  remainingSEmpty, counter := remainingSOut.IsEmpty(counter, context);
}
