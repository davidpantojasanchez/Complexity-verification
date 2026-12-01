include "../Reductions/SetSystemIncidence.dfy"
include "../Budgets/BudgetsIncidence.dfy"
include "../Collections/ConcreteSet.dfy"
include "../Foundations/LoopCosts.dfy"

// For each source element, collect all source sets that contain it.
method BuildIncidenceFamily<T>(U:Set<T>, S:SetSet<T>, ghost weight:T -> nat, ghost counter_in:nat, ghost n:nat)
    returns (family:SetSetSet<T>, ghost counter:nat)
  // Representation in
  requires U.Valid() && S.Valid()
  requires U.SizeBound(weight) <= n && S.SizeBound(weight) <= n
  // Representation out
  ensures family.DefaultUniverse()
  ensures family.SizeBound(weight) <= IncidenceConstructionSizeBound(n)
  // State out
  ensures family.Model() == IncidenceFamily(U.Model(), S.Model())
  // Cost
  ensures counter_in < counter <= counter_in + BudgetBuildIncidenceFamily(n)
{
  ghost var size := IncidenceConstructionSizeBound(n);
  ghost var context := SetContext(weight, size);
  ghost var familyUniverse := IncidenceFamily(U.Model(), S.Model());
  family, counter := NewSetSetSet(counter_in, universe := familyUniverse);
  incidence_cardinality_bound_setsetset(S.Model(), U.Model(), familyUniverse);
  incidence_family_size_bound(S, family, weight, n);

  var remainingU:Set<T> := U;
  var remainingUEmpty:bool;
  remainingUEmpty, counter := remainingU.IsEmpty(counter, context);
  ghost var loopBase := counter_in + 2*BudgetOperation(size);
  linear_loop_budget_zero(loopBase, BudgetBuildIncidenceFamilyStep(n));
  while !remainingUEmpty
    // Progress
    decreases remainingU.Cardinality()
    invariant remainingUEmpty == (remainingU.Model() == {})
    // Representation
    invariant family.Valid() && family.USizeBound(weight) <= size
    invariant remainingU.Within(U)
    // State
    invariant family.Universe() == familyUniverse
    invariant family.Model() == IncidenceFamily(U.Model() - remainingU.Model(), S.Model())
    // Cost
    invariant counter_in < counter
    invariant counter <= LinearLoopBudget(loopBase, BudgetBuildIncidenceFamilyStep(n), U.Cardinality() - remainingU.Cardinality())
  {
    linear_loop_budget_step(loopBase, BudgetBuildIncidenceFamilyStep(n), U.Cardinality() - remainingU.Cardinality());
    remainingU, family, remainingUEmpty, counter := BuildIncidenceFamilyStep(U, S, remainingU, family, weight, counter, n);
  }
  linear_loop_budget_bound(loopBase, BudgetBuildIncidenceFamilyStep(n), U.Cardinality() - remainingU.Cardinality(), n);
}


method BuildIncidenceFamilyStep<T>(U:Set<T>, S:SetSet<T>, remainingU:Set<T>, family:SetSetSet<T>,
    ghost weight:T -> nat, ghost counter_in:nat, ghost n:nat)
    returns (remainingUOut:Set<T>, familyOut:SetSetSet<T>, remainingUEmpty:bool, ghost counter:nat)
  // Progress in
  requires remainingU.Model() != {}
  // Representation in
  requires U.SizeBound(weight) <= IncidenceConstructionSizeBound(n)
  requires family.USizeBound(weight) <= IncidenceConstructionSizeBound(n)
  requires S.SizeBound(weight) <= n
  requires S.Valid()
  requires family.Valid()
  requires family.Universe() == IncidenceFamily(U.Model(), S.Model())
  requires remainingU.Within(U)
  // State in
  requires family.Model() == IncidenceFamily(U.Model() - remainingU.Model(), S.Model())
  // Progress out
  ensures remainingUEmpty == (remainingUOut.Model() == {})
  ensures remainingUOut.Cardinality() == remainingU.Cardinality() - 1
  // Representation out
  ensures familyOut.Valid()
  ensures familyOut.Universe() == family.Universe()
  ensures familyOut.USizeBound(weight) == family.USizeBound(weight)
  ensures remainingUOut.Within(U)
  // State out
  ensures familyOut.Model() == IncidenceFamily(U.Model() - remainingUOut.Model(), S.Model())
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetBuildIncidenceFamilyStep(n)
{
  ghost var size := IncidenceConstructionSizeBound(n);
  ghost var context := SetContext(weight, size);
  remainingU.within_bound(U, context);
  var element:T;
  element, counter := remainingU.Pick(counter_in, context);
  remainingUOut, counter := remainingU.Remove(element, counter, context);

  var incidentSets:SetSet<T>;
  incidentSets, counter := BuildIncidenceSet(S, element, weight, counter, n);
  incidentSets.within_bound(S, context);
  assert incidentSets.Model() in family.Universe();
  familyOut, counter := family.Add(incidentSets, counter, context);
  reveal familyOut.UCardinality1(), familyOut.UCardinality2(), family.UCardinality1(), family.UCardinality2();

  remainingUEmpty, counter := remainingUOut.IsEmpty(counter, context);
  assert U.Model() - remainingUOut.Model() == (U.Model() - remainingU.Model()) + {element};
  assert familyOut.Model() == IncidenceFamily((U.Model() - remainingU.Model()) + {element}, S.Model());
}


method BuildIncidenceSet<T>(S:SetSet<T>, element:T, ghost weight:T -> nat, ghost counter_in:nat, ghost n:nat)
    returns (incidentSets:SetSet<T>, ghost counter:nat)
  // Representation in
  requires S.Valid() && S.SizeBound(weight) <= n
  requires weight(element) <= IncidenceConstructionSizeBound(n)
  // Representation out
  ensures incidentSets.Within(S)
  // State out
  ensures incidentSets.Model() == IncidentSets(S.Model(), element)
  // Cost
  ensures counter_in < counter <= counter_in + BudgetBuildIncidenceSet(n)
{
  ghost var size := IncidenceConstructionSizeBound(n);
  ghost var context := SetContext(weight, size);
  incidentSets, counter := NewSetSet(counter_in, universe := S.Model());
  var remainingS:SetSet<T> := S;
  var remainingSEmpty:bool;
  remainingSEmpty, counter := remainingS.IsEmpty(counter, context);
  ghost var loopBase := counter_in + 2*BudgetOperation(size);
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

  var member:Set<T>;
  member, counter := remainingS.Pick(counter_in, context);
  remainingSOut, counter := remainingS.Remove(member, counter, context);

  var containsElement:bool;
  containsElement, counter := member.Contains(element, counter, context);
  if (containsElement) {
    incidentSetsOut, counter := incidentSetsOut.Add(member, counter, context);
  }
  remainingSEmpty, counter := remainingSOut.IsEmpty(counter, context);
}
