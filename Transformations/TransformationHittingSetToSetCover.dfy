include "../Polynomial/PolynomialSetCover.dfy"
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
proven polynomial in PolynomialSetCover.dfy.
*/

// Transformation method that implements the mathematical reduction defined in ReductionHittingSetToSetCover.dfy.
method {:isolate_assertions} TransformHittingSetToSetCover<T(!new)>(instance:SetSystemInstance<T>, ghost weight:T -> nat)
    returns (r:SetCoverSetInstance<T>, ghost counter:nat)
  // Representation in
  requires instance.universe.Init() && instance.sets.Init()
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
  budget_transform_hitting_set_to_set_cover_input_bound(instance, weight);
  ghost var n := instance.SizeBound(weight);
  ghost var size := HittingSetConstructionSizeBound(n);
  ghost var primitiveBudget := BudgetPrimitiveStep(size);
  ghost var context := BitSetCost(weight, size);
  var empty_set:Set<T>; empty_set, counter := New_Set();
  assert counter <= primitiveBudget;
  var S_contains_empty:bool; S_contains_empty, counter := S.Contains(empty_set, counter, context);
  assert counter <= 2*primitiveBudget;
  // An empty source member makes the Hitting Set instance negative.
  if (S_contains_empty) {
    ghost var SS_universe := (set s | s in S.Model() :: {s});
    var SS:SetSetSet<T>; SS, counter := New_SetSetSet(counter, universe := SS_universe);
    assert |SS_universe| == S.Cardinality() by {
      var singleton := (s:set<T>) => {s};
      assert SS_universe == Image_set(S.Model(), singleton);
      injective_image_cardinality_set(S.Model(), singleton);
    }
    hitting_set_output_size_bound(S, SS, weight, n);
    var S':SetSet<T>; S' := S;
    var S'_empty:bool; S'_empty, counter := S'.IsEmpty(counter, context);

    ghost var loopBase := 4*primitiveBudget;
    linear_loop_budget_zero(loopBase, BudgetAddSingletonSourceSet(size));
    while (!S'_empty)
      // Progress
      decreases S'.Cardinality()
      invariant S'_empty == (S'.Model() == {})
      // Representation
      invariant SS.USizeBound(weight) <= size
      invariant SS.Valid()
      invariant S'.Within(S)
      // State
      invariant SS.Universe() == SS_universe
      invariant SS.Model() == (set s | s in (S.Model() - S'.Model()) :: {s})
      // Cost
      invariant 0 < counter
      invariant counter <= LinearLoopBudget(loopBase, BudgetAddSingletonSourceSet(size), S.Cardinality() - S'.Cardinality())
    {
      linear_loop_budget_step(loopBase, BudgetAddSingletonSourceSet(size), S.Cardinality() - S'.Cardinality());
      S', SS, S'_empty, counter := AddSingletonSourceSet(S, S', SS, weight, counter, size);
    }

    linear_loop_budget_bound(loopBase, BudgetAddSingletonSourceSet(size), S.Cardinality() - S'.Cardinality(), n);
    assert SS.Model() == (set s | s in S.Model() :: {s});
    nat_bits_monotonic(0, k);
    r := SetCoverSetInstance(S, SS, 0);
    hitting_set_output_input_bound(instance, r, weight);
    return r, counter;
  }
  ghost var SS_universe := (set u | u in U.Model() :: IncidentSets(S.Model(), u));
  var SS:SetSetSet<T>; SS, counter := New_SetSetSet(counter, universe := SS_universe);
  incidence_cardinality_bound_setsetset(S.Model(), U.Model(), SS.Universe());
  hitting_set_output_size_bound(S, SS, weight, n);
  var U':Set<T>; U' := U;
  var U'_empty:bool; U'_empty, counter := U'.IsEmpty(counter, context);
  ghost var loopBase := 4*primitiveBudget;
  assert counter <= loopBase;
  linear_loop_budget_zero(loopBase, BudgetBuildIncidenceSet(n));
  while (!U'_empty)
    // Progress
    decreases U'.Cardinality()
    invariant U'_empty == (U'.Model() == {})
    // Representation
    invariant SS.USizeBound(weight) <= size
    invariant SS.Valid()
    invariant U'.Within(U)
    // State
    invariant SS.Universe() == SS_universe
    invariant SS.Model() == (set u | u in (U.Model() - U'.Model()) :: IncidentSets(S.Model(), u))
    // Cost
    invariant 0 < counter
    invariant counter <= LinearLoopBudget(loopBase, BudgetBuildIncidenceSet(n), U.Cardinality() - U'.Cardinality())
  {
    linear_loop_budget_step(loopBase, BudgetBuildIncidenceSet(n), U.Cardinality() - U'.Cardinality());
    U', SS, U'_empty, counter := BuildIncidenceSet(U, S, U', SS, weight, counter, n);
  }

  linear_loop_budget_bound(loopBase, BudgetBuildIncidenceSet(n), U.Cardinality() - U'.Cardinality(), n);
  difference_empty_set(U.Model(), U'.Model());
  r := SetCoverSetInstance(S, SS, k);
  hitting_set_output_input_bound(instance, r, weight);
  return r, counter;
}

method BuildIncidenceSet<T>(U:Set<T>, S:SetSet<T>, U':Set<T>, SS:SetSetSet<T>,
    ghost weight:T -> nat, ghost counter_in:nat, ghost n:nat)
    returns (U'':Set<T>, SS':SetSetSet<T>, U''_empty:bool, ghost counter:nat)
  // Progress in
  requires U'.Model() != {}
  // Representation in
  requires U.SizeBound(weight) <= HittingSetConstructionSizeBound(n) && S.SizeBound(weight) <= HittingSetConstructionSizeBound(n)
  requires SS.USizeBound(weight) <= HittingSetConstructionSizeBound(n)
  requires S.Cardinality() <= n
  requires S.Init()
  requires SS.Valid()
  requires SS.Universe() == (set u | u in U.Model() :: IncidentSets(S.Model(), u))
  requires U'.Within(U)
  // State in
  requires SS.Model() == (set u | u in (U.Model() - U'.Model()) :: IncidentSets(S.Model(), u))
  // Progress out
  ensures U''_empty == (U''.Model() == {})
  ensures U''.Cardinality() == U'.Cardinality() - 1
  // Representation out
  ensures SS'.Valid()
  ensures SS'.Universe() == SS.Universe()
  ensures SS'.USizeBound(weight) == SS.USizeBound(weight)
  ensures U''.Within(U)
  // State out
  ensures SS'.Model() == (set u | u in (U.Model() - U''.Model()) :: IncidentSets(S.Model(), u))
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetBuildIncidenceSet(n)
{
  ghost var size := HittingSetConstructionSizeBound(n);
  ghost var context := BitSetCost(weight, size);
  ghost var primitiveBudget := BudgetPrimitiveStep(size);
  U'.within_bound(U, context);
  var u:T; u, counter := U'.Pick(counter_in, context);
  U'', counter := U'.Remove(u, counter, context);

  var sets_in_S_that_contain_u:SetSet<T>; sets_in_S_that_contain_u, counter := New_SetSet(counter, universe := S.Model());
  reveal sets_in_S_that_contain_u.UCardinality1();
  var S':SetSet<T>; S' := S;
  var S'_empty; S'_empty, counter := S'.IsEmpty(counter, context);
  ghost var loopBase := counter_in + 4*primitiveBudget;
  linear_loop_budget_zero(loopBase, BudgetAddIncidentSourceSet(size));
  while (!S'_empty)
    // Progress
    decreases S'.Cardinality()
    invariant S'_empty == (S'.Model() == {})
    // Representation
    invariant weight(u) <= size
    invariant S'.Within(S)
    invariant sets_in_S_that_contain_u.Within(S)
    // State
    invariant sets_in_S_that_contain_u.Model() == IncidentSets(S.Model() - S'.Model(), u)
    // Cost
    invariant counter_in < counter
    invariant counter <= LinearLoopBudget(loopBase, BudgetAddIncidentSourceSet(size), S.Cardinality() - S'.Cardinality())
  {
    linear_loop_budget_step(loopBase, BudgetAddIncidentSourceSet(size), S.Cardinality() - S'.Cardinality());
    S', sets_in_S_that_contain_u, S'_empty, counter := AddIncidentSourceSet(
      S, S', u, sets_in_S_that_contain_u, weight, counter, size);
  }
  linear_loop_budget_bound(loopBase, BudgetAddIncidentSourceSet(size), S.Cardinality() - S'.Cardinality(), n);
  sets_in_S_that_contain_u.within_bound(S, context);
  assert sets_in_S_that_contain_u.Model() in SS.Universe() by {
    assert sets_in_S_that_contain_u.Model() == IncidentSets(S.Model(), u);
    assert u in U.Model();
  }
  SS', counter := SS.Add(sets_in_S_that_contain_u, counter, context);
  reveal SS'.UCardinality1(), SS'.UCardinality2(), SS.UCardinality1(), SS.UCardinality2();

  U''.within_bound(U, context);
  U''_empty, counter := U''.IsEmpty(counter, context);
  assert SS'.Model() == (set v | v in (U.Model() - U''.Model()) :: IncidentSets(S.Model(), v)) by {
    assert (S.Model() - S'.Model()) == S.Model();
    assert SS'.Model() == (set v | v in (U.Model() - U'.Model()) + {u} :: IncidentSets(S.Model(), v));
    assert (U.Model() - U''.Model()) == (U.Model() - U'.Model()) + {u};
  }
}

method AddIncidentSourceSet<T>(S:SetSet<T>, S':SetSet<T>, u:T, sets_in_S_that_contain_u:SetSet<T>,
    ghost weight:T -> nat, ghost counter_in:nat, ghost size:nat)
    returns (S'':SetSet<T>, sets_in_S_that_contain_u':SetSet<T>, S''_empty:bool, ghost counter:nat)
  // Progress in
  requires S'.Model() != {}
  // Representation in
  requires S.SizeBound(weight) <= size
  requires weight(u) <= size
  requires S'.Within(S)
  requires sets_in_S_that_contain_u.Within(S)
  // State in
  requires sets_in_S_that_contain_u.Model() == IncidentSets(S.Model() - S'.Model(), u)
  // Progress out
  ensures S''_empty == (S''.Model() == {})
  ensures S''.Cardinality() == S'.Cardinality() - 1
  // Representation out
  ensures S''.Within(S)
  ensures sets_in_S_that_contain_u'.Within(S)
  // State out
  ensures sets_in_S_that_contain_u'.Model() == IncidentSets(S.Model() - S''.Model(), u)
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetAddIncidentSourceSet(size)
{
  ghost var context := BitSetCost(weight, size);
  S'.within_bound(S, context);
  sets_in_S_that_contain_u.within_bound(S, context);
  sets_in_S_that_contain_u' := sets_in_S_that_contain_u;

  var s:Set<T>; s, counter := S'.Pick(counter_in, context);
  S'', counter := S'.Remove(s, counter, context);

  var s_contains_u:bool;
  s_contains_u, counter := s.Contains(u, counter, context);
  if (s_contains_u) {
    sets_in_S_that_contain_u', counter := sets_in_S_that_contain_u'.Add(s, counter, context);
  }
  S''_empty, counter := S''.IsEmpty(counter, context);
}

method AddSingletonSourceSet<T>(S:SetSet<T>, S':SetSet<T>, SS:SetSetSet<T>,
    ghost weight:T -> nat, ghost counter_in:nat, ghost size:nat)
    returns (S'':SetSet<T>, SS':SetSetSet<T>, S''_empty:bool, ghost counter:nat)
  // Progress in
  requires S'.Model() != {}
  // Representation in
  requires S.SizeBound(weight) <= size
  requires SS.USizeBound(weight) <= size
  requires SS.Valid()
  requires SS.Universe() == (set s | s in S.Model() :: {s})
  requires S'.Within(S)
  // State in
  requires SS.Model() == (set s | s in (S.Model() - S'.Model()) :: {s})
  // Progress out
  ensures S''_empty == (S''.Model() == {})
  ensures S''.Cardinality() == S'.Cardinality() - 1
  // Representation out
  ensures SS'.Valid()
  ensures SS'.Universe() == SS.Universe()
  ensures SS'.USizeBound(weight) == SS.USizeBound(weight)
  ensures S''.Within(S)
  // State out
  ensures SS'.Model() == (set s | s in (S.Model() - S''.Model()) :: {s})
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetAddSingletonSourceSet(size)
{
  ghost var context := BitSetCost(weight, size);
  S'.within_bound(S, context);
  var s:Set<T>; s, counter := S'.Pick(counter_in, context);
  S'', counter := S'.Remove(s, counter, context);
  var s_set:SetSet<T>; s_set, counter := New_SetSet(counter, universe := S.Model());
  reveal s_set.UCardinality1();
  s_set, counter := s_set.Add(s, counter, context);
  s_set.within_bound(S, context);
  SS', counter := SS.Add(s_set, counter, context);
  reveal SS'.UCardinality1(), SS'.UCardinality2(), SS.UCardinality1(), SS.UCardinality2();
  S''_empty, counter := S''.IsEmpty(counter, context);
}
