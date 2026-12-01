include "../Budgets/BudgetsRelabeling.dfy"
include "../Collections/ConcreteMap.dfy"
include "../Collections/ConcreteSet.dfy"
include "../Foundations/LoopCosts.dfy"
include "../Foundations/CollectionLaws.dfy"
include "../Problems/CDPCLemmas.dfy"
include "../Problems/SetSystemRelabeling.dfy"

/*
Shared costed relabeling primitives that replace set-valued labels (`set<T>`)
with atomic natural identifiers (`1..|labels|`) under a single phase scale `n`.
*/

// Main relabeling methods

method RelabelSetSystem<T(!new)>(
    instance:SetSystemSetInstance<T>, ghost weight:T -> nat, ghost counter_in:nat)
    returns (r:SetSystemInstance<nat>, ghost labels:map<set<T>, nat>, ghost counter:nat)
  // Representation in
  requires instance.universe.Valid() && instance.sets.Valid()
  // State in
  requires SetSystemMembersWithinUniverse(instance.universe.Model(), instance.sets.Model())
  // Representation out
  ensures r.universe.DefaultUniverse() && r.sets.DefaultUniverse()
  ensures r.Size(NatBits) <= BudgetRelabelSetSystemOutputSize(instance.Size(weight))
  // State out
  ensures labels.Keys == instance.universe.Model() && InjectiveMap(labels)
  ensures r.Model() == RelabelSetSystemModel(instance.Model(), labels)
  // Cost
  ensures counter_in < counter <= counter_in + BudgetRelabelSetSystem(instance.Size(weight))
{
  ghost var n := instance.SizeBound(weight);
  var ids:Map_Set_T<T, nat>;
  ids, counter := NumberSets(instance.universe, weight, n, counter_in);
  var universeOut:Set<nat>;
  universeOut, counter := RelabelSetSet(instance.universe, ids, weight, n, counter);
  var setsOut:SetSet<nat>;
  setsOut, counter := RelabelSetSetSet(instance.sets, ids, weight, n, counter);
  r := SetSystemInstance(universeOut, setsOut, instance.k);
  labels := ids.Model();
  relabel_set_system_input_bound(instance, weight);
  relabel_set_system_output_size_bound(instance, r, weight);
}

// Number every set label in `labels` bijectively with `1..labels.Cardinality()`.
method NumberSets<T(!new)>(
    labels:SetSet<T>, ghost weight:T -> nat, ghost n:nat, ghost counter_in:nat := 0)
    returns (ids:Map_Set_T<T, nat>, ghost counter:nat)
  // Representation in
  requires labels.Valid() && labels.SizeBound(weight) <= n
  // Representation out
  ensures ids.DefaultUniverse()
  ensures ids.USizeBound(weight, NatBits) <= RelabelSizeBound(n)
  // State out
  ensures ids.Model().Keys == labels.Model()
  ensures InjectiveMap(ids.Model())
  ensures forall item | item in ids.Model() :: 1 <= ids.Model()[item] <= labels.Cardinality()
  ensures forall item | item in ids.Model() :: NatBits(ids.Model()[item]) <= n
  // Cost
  ensures counter_in < counter <= counter_in + BudgetNumberSetsPhase(n)
{
  relabel_bounds(n);
  ghost var bound := RelabelSizeBound(n);
  ghost var setContext := SetContext(weight, bound);
  ghost var step := BudgetRelabelStep(n);
  ids, counter := NewMap_Set_T(counter_in);
  ids.u_leaf_bits_bound(n, weight, NatBits);
  var remaining:SetSet<T> := labels;
  assert remaining.Size(weight) <= bound;
  var count:nat;
  count, counter := remaining.Count(counter, setContext);
  ghost var loopBase := counter_in + 2*step;
  assert counter <= loopBase;
  linear_loop_budget_zero(loopBase, 4*step);
  while count != 0
    // Progress
    decreases count
    invariant count == remaining.Cardinality()
    // Representation
    invariant remaining.Within(labels)
    invariant ids.DefaultUniverse()
    invariant ids.Cardinality() <= labels.Cardinality() - count
    invariant ids.UCardinalityKeys() <= n
    invariant ids.ULeafBits(weight, NatBits) <= n
    // State
    invariant ids.Model().Keys == labels.Model() - remaining.Model()
    invariant count <= labels.Cardinality()
    invariant InjectiveMap(ids.Model())
    invariant forall item | item in ids.Model() :: count < ids.Model()[item] <= labels.Cardinality()
    invariant forall item | item in ids.Model() :: NatBits(ids.Model()[item]) <= n
    // Cost
    invariant counter_in < counter <= LinearLoopBudget(loopBase, 4*step, labels.Cardinality() - count)
  {
    linear_loop_budget_step(loopBase, 4*step, labels.Cardinality() - count);
    remaining, ids, count, counter := NumberSetsStep(labels, remaining, ids, count, weight, n, counter);
  }
  assert labels.Cardinality() <= n;
  linear_loop_budget_bound(loopBase, 4*step, labels.Cardinality(), n);
  assert counter_in < counter <= counter_in + BudgetNumberSetsPhase(n);
  assert remaining.Model() == {};
  difference_empty_set(labels.Model(), remaining.Model());
  ids.u_volume_bound(n, n);
  ids.u_size_bound(n*(1+n), n, weight, NatBits);
}

// Relabel a `SetSet<T>` into a `Set<nat>` using `ids`.
method RelabelSetSet<T(!new)>(
    items:SetSet<T>, ids:Map_Set_T<T, nat>,
    ghost weight:T -> nat, ghost n:nat, ghost counter_in:nat)
    returns (result:Set<nat>, ghost counter:nat)
  // Representation in
  requires 1 <= n && items.Valid() && items.SizeBound(weight) <= n
  requires ids.Valid() && ids.SizeBound(weight, NatBits) <= RelabelSizeBound(n)
  // State in
  requires items.Model() <= ids.Model().Keys
  requires forall item | item in ids.Model() :: NatBits(ids.Model()[item]) <= n
  // Representation out
  ensures result.DefaultUniverse()
  ensures result.Cardinality() <= items.Cardinality()
  ensures result.ULeafBits(NatBits) <= n
  ensures result.USizeBound(NatBits) <= RepresentationSizeBound(n, SetEntryWidth(n))
  ensures result.SizeBound(NatBits) <= RelabelSizeBound(n)
  // State out
  ensures result.Model() == ImageMap_set(items.Model(), ids.Model())
  // Cost
  ensures counter_in < counter <= counter_in + BudgetRelabelSetSetPhase(n)
{
  relabel_bounds(n);
  ghost var bound := RelabelSizeBound(n);
  ghost var setContext := SetContext(weight, bound);
  ghost var step := BudgetRelabelStep(n);
  result, counter := NewSet(counter_in);
  result.u_leaf_bits_bound(n, NatBits);
  var remaining:SetSet<T> := items;
  var empty:bool;
  empty, counter := remaining.IsEmpty(counter, setContext);
  ghost var loopBase := counter_in + 2*step;
  linear_loop_budget_zero(loopBase, 5*step);
  while !empty
    // Progress
    decreases remaining.Cardinality()
    invariant empty == (remaining.Model() == {})
    // Representation
    invariant remaining.Within(items)
    invariant result.DefaultUniverse()
    invariant result.Cardinality() <= items.Cardinality() - remaining.Cardinality()
    invariant result.ULeafBits(NatBits) <= n
    // State
    invariant result.Model() == ImageMap_set(items.Model() - remaining.Model(), ids.Model())
    // Cost
    invariant counter_in < counter <= LinearLoopBudget(loopBase, 5*step, items.Cardinality() - remaining.Cardinality())
  {
    linear_loop_budget_step(loopBase, 5*step, items.Cardinality() - remaining.Cardinality());
    remaining, result, empty, counter := RelabelSetSetStep(items, remaining, result, ids, weight, n, counter);
  }
  difference_empty_set(items.Model(), remaining.Model());
  result.u_size_bound(n, n, NatBits);
  linear_loop_budget_bound(loopBase, 5*step, items.Cardinality(), n);
}

// Relabel a `SetSetSet<T>` into a `SetSet<nat>` using `ids`.
method RelabelSetSetSet<T(!new)>(
    families:SetSetSet<T>, ids:Map_Set_T<T, nat>,
    ghost weight:T -> nat, ghost n:nat, ghost counter_in:nat)
    returns (result:SetSet<nat>, ghost counter:nat)
  // Representation in
  requires 1 <= n && families.Valid() && families.SizeBound(weight) <= n
  requires ids.Valid() && ids.SizeBound(weight, NatBits) <= RelabelSizeBound(n)
  // State in
  requires forall s | s in families.Model() :: s <= ids.Model().Keys
  requires forall item | item in ids.Model() :: NatBits(ids.Model()[item]) <= n
  // Representation out
  ensures result.DefaultUniverse()
  ensures result.SizeBound(NatBits) <= RelabelSizeBound(n)
  // State out
  ensures result.Model() == (set s | s in families.Model() :: ImageMap_set(s, ids.Model()))
  // Cost
  ensures counter_in < counter <= counter_in + BudgetRelabelSetSetSetPhase(n)
{
  relabel_bounds(n);
  ghost var bound := RelabelSizeBound(n);
  ghost var setContext := SetContext(weight, bound);
  ghost var step := BudgetRelabelStep(n);
  result, counter := NewSetSet(counter_in);
  result.u_leaf_bits_bound(n, NatBits);
  var remaining:SetSetSet<T> := families;
  var empty:bool;
  empty, counter := remaining.IsEmpty(counter, setContext);
  ghost var loopBase := counter_in + 2*step;
  linear_loop_budget_zero(loopBase, BudgetRelabelSetSetSetStep(n));
  while !empty
    // Progress
    decreases remaining.Cardinality()
    invariant empty == (remaining.Model() == {})
    // Representation
    invariant remaining.Within(families)
    invariant result.DefaultUniverse()
    invariant result.Cardinality() <= families.Cardinality() - remaining.Cardinality()
    invariant result.UCardinality1() <= n && result.ULeafBits(NatBits) <= n
    // State
    invariant result.Model() == (set s | s in families.Model() - remaining.Model() :: ImageMap_set(s, ids.Model()))
    // Cost
    invariant counter_in < counter <= LinearLoopBudget(loopBase, BudgetRelabelSetSetSetStep(n), families.Cardinality() - remaining.Cardinality())
  {
    linear_loop_budget_step(loopBase, BudgetRelabelSetSetSetStep(n), families.Cardinality() - remaining.Cardinality());
    remaining, result, empty, counter := RelabelSetSetSetStep(families, remaining, result, ids, weight, n, counter);
  }
  difference_empty_set(families.Model(), remaining.Model());
  result.u_volume_bound(n, n);
  result.u_size_bound(n*(1+n), n, NatBits);
  linear_loop_budget_bound(loopBase, BudgetRelabelSetSetSetStep(n), families.Cardinality(), n);
}

// Relabel a single candidate answer map `Map_Set_T<T, bool>` into `Map<nat, bool>`.
method RelabelAnswers<T(!new)>(
    candidate:Map_Set_T<T, bool>, ids:Map_Set_T<T, nat>,
    ghost weight:T -> nat, ghost n:nat, ghost counter_in:nat)
    returns (result:Map<nat, bool>, ghost counter:nat)
  // Representation in
  requires 1 <= n && candidate.Valid() && candidate.SizeBound(weight, BoolBits) <= n
  requires ids.Valid() && ids.SizeBound(weight, NatBits) <= RelabelSizeBound(n)
  // State in
  requires InjectiveMap(ids.Model()) && candidate.Model().Keys <= ids.Model().Keys
  requires forall item | item in ids.Model() :: NatBits(ids.Model()[item]) <= n
  // Representation out
  ensures result.DefaultUniverse()
  ensures result.Cardinality() <= candidate.Cardinality()
  ensures result.ULeafBits(NatBits, BoolBits) <= n
  ensures result.SizeBound(NatBits, BoolBits) <= RepresentationSizeBound(n, MapEntryWidth(n))
  // State out
  ensures result.Model() == RelabelCandidate(candidate.Model(), ids.Model())
  // Cost
  ensures counter_in < counter <= counter_in + BudgetRelabelAnswersPhase(n)
{
  relabel_bounds(n);
  ghost var bound := RelabelSizeBound(n);
  ghost var candContext := MapContext(weight, BoolBits, bound);
  ghost var step := BudgetRelabelStep(n);
  result, counter := NewMap(counter_in);
  result.u_leaf_bits_bound(n, NatBits, BoolBits);
  var remaining:Map_Set_T<T, bool> := candidate;
  var empty:bool;
  empty, counter := remaining.IsEmpty(counter, candContext);
  ghost var loopBase := counter_in + 2*step;
  linear_loop_budget_zero(loopBase, 6*step);
  while !empty
    // Progress
    decreases remaining.Cardinality()
    invariant empty == (remaining.Model() == map[])
    // Representation
    invariant remaining.Within(candidate)
    invariant result.DefaultUniverse()
    invariant result.Cardinality() <= candidate.Cardinality() - remaining.Cardinality()
    invariant result.ULeafBits(NatBits, BoolBits) <= n
    // State
    invariant result.Model().Keys == ImageMap_set(candidate.Model().Keys - remaining.Model().Keys, ids.Model())
    invariant forall q | q in candidate.Model().Keys - remaining.Model().Keys ::
      ids.Model()[q] in result.Model() && result.Model()[ids.Model()[q]] == candidate.Model()[q]
    // Cost
    invariant counter_in < counter <= LinearLoopBudget(loopBase, 6*step, candidate.Cardinality() - remaining.Cardinality())
  {
    linear_loop_budget_step(loopBase, 6*step, candidate.Cardinality() - remaining.Cardinality());
    remaining, result, empty, counter := RelabelAnswersStep(candidate, remaining, result, ids, weight, n, counter);
  }
  difference_empty_set(candidate.Model().Keys, remaining.Model().Keys);
  assert result.Model() == RelabelCandidate(candidate.Model(), ids.Model()) by {
    var expected := RelabelCandidate(candidate.Model(), ids.Model());
    assert result.Model().Keys == expected.Keys;
    forall q' | q' in result.Model().Keys ensures result.Model()[q'] == expected[q'] {
      var q :| q in candidate.Model().Keys && ids.Model()[q] == q';
      assert result.Model()[q'] == candidate.Model()[q] == expected[q'];
    }
  }
  result.u_size_bound(n, n, NatBits, BoolBits);
  linear_loop_budget_bound(loopBase, 6*step, candidate.Cardinality(), n);
}

// Generic relabeling of `Map_MapSet_T<T, bool, R>` into `Map_Map_T<nat, bool, R>`.
// Reused identically for CDPC `fitness` (`R = bool`) and `multiplicity` (`R = nat`).
method {:isolate_assertions} RelabelCandidateTable<T(!new), R(==)>(
    table:Map_MapSet_T<T, bool, R>, ids:Map_Set_T<T, nat>,
    ghost weight:T -> nat, ghost valueWeight:R -> nat, ghost n:nat, ghost counter_in:nat)
    returns (result:Map_Map_T<nat, bool, R>, ghost counter:nat)
  // Representation in
  requires 1 <= n && table.Valid() && table.SizeBound(weight, BoolBits, valueWeight) <= n
  requires ids.Valid() && ids.SizeBound(weight, NatBits) <= RelabelSizeBound(n)
  // State in
  requires InjectiveMap(ids.Model())
  requires forall c | c in table.Model().Keys :: c.Keys <= ids.Model().Keys
  requires forall item | item in ids.Model() :: NatBits(ids.Model()[item]) <= n
  // Representation out
  ensures result.DefaultUniverse()
  ensures result.SizeBound(NatBits, BoolBits, valueWeight) <= RelabelSizeBound(n)
  // State out
  ensures result.Model() == RelabelCandidateMap(table.Model(), ids.Model())
  // Cost
  ensures counter_in < counter <= counter_in + BudgetRelabelCandidateTablePhase(n)
{
  relabel_bounds(n);
  ghost var bound := RelabelSizeBound(n);
  ghost var tableContext := NestedMapContext(weight, BoolBits, valueWeight, bound);
  ghost var step := BudgetRelabelStep(n);
  result, counter := NewMap_Map_T(counter_in);
  result.u_leaf_bits_bound(n, NatBits, BoolBits, valueWeight);
  relabel_candidate_table_matches_init(table.Model(), ids.Model());
  var remaining:Map_MapSet_T<T, bool, R> := table;
  assert remaining.Size(weight, BoolBits, valueWeight) <= bound;
  var empty:bool;
  empty, counter := remaining.IsEmpty(counter, tableContext);
  ghost var loopBase := counter_in + 2*step;
  assert counter <= loopBase;
  linear_loop_budget_zero(loopBase, BudgetRelabelCandidateTableStep(n));
  while !empty
    // Progress
    decreases remaining.Cardinality()
    invariant empty == (remaining.Model() == map[])
    // Representation
    invariant remaining.Within(table)
    invariant result.DefaultUniverse()
    invariant result.Cardinality() <= table.Cardinality() - remaining.Cardinality()
    invariant result.UCardinalityKeys() <= n
    invariant result.ULeafBits(NatBits, BoolBits, valueWeight) <= n
    // State
    invariant RelabelCandidateTableMatches(table.Model(), remaining.Model(), result.Model(), ids.Model())
    // Cost
    invariant counter_in < counter <= LinearLoopBudget(loopBase, BudgetRelabelCandidateTableStep(n), table.Cardinality() - remaining.Cardinality())
  {
    linear_loop_budget_step(loopBase, BudgetRelabelCandidateTableStep(n), table.Cardinality() - remaining.Cardinality());
    remaining, result, empty, counter := RelabelCandidateTableStep(table, remaining, result, ids, weight, valueWeight, n, counter);
  }
  assert remaining.Cardinality() == 0;
  assert table.Cardinality() <= n;
  linear_loop_budget_bound(loopBase, BudgetRelabelCandidateTableStep(n), table.Cardinality(), n);
  assert counter_in < counter <= counter_in + BudgetRelabelCandidateTablePhase(n);
  result.u_volume_bound(n, n);
  result.u_size_bound(n*(1+n), n, NatBits, BoolBits, valueWeight);
  relabel_candidate_table_matches_done(table.Model(), remaining.Model(), result.Model(), ids.Model());
}

// Loop step helpers

// One iteration of `NumberSets`.
method NumberSetsStep<T(!new)>(
    labels:SetSet<T>, remaining:SetSet<T>, ids:Map_Set_T<T, nat>, count:nat,
    ghost weight:T -> nat, ghost n:nat, ghost counter_in:nat)
    returns (remainingOut:SetSet<T>, idsOut:Map_Set_T<T, nat>, countOut:nat, ghost counter:nat)
  // Progress in
  requires count != 0 && count == remaining.Cardinality()
  // Representation in
  requires labels.Valid() && labels.SizeBound(weight) <= n
  requires remaining.Within(labels)
  requires ids.DefaultUniverse()
  requires ids.Cardinality() <= labels.Cardinality() - count
  requires ids.UCardinalityKeys() <= n
  requires ids.ULeafBits(weight, NatBits) <= n
  // State in
  requires ids.Model().Keys == labels.Model() - remaining.Model()
  requires count <= labels.Cardinality()
  requires InjectiveMap(ids.Model())
  requires forall item | item in ids.Model() :: count < ids.Model()[item] <= labels.Cardinality()
  requires forall item | item in ids.Model() :: NatBits(ids.Model()[item]) <= n
  // Progress out
  ensures countOut == remainingOut.Cardinality()
  ensures countOut == count - 1
  // Representation out
  ensures remainingOut.Within(labels)
  ensures idsOut.DefaultUniverse()
  ensures idsOut.Cardinality() <= labels.Cardinality() - countOut
  ensures idsOut.UCardinalityKeys() <= n
  ensures idsOut.ULeafBits(weight, NatBits) <= n
  // State out
  ensures idsOut.Model().Keys == labels.Model() - remainingOut.Model()
  ensures InjectiveMap(idsOut.Model())
  ensures forall item | item in idsOut.Model() :: countOut < idsOut.Model()[item] <= labels.Cardinality()
  ensures forall item | item in idsOut.Model() :: NatBits(idsOut.Model()[item]) <= n
  // Cost
  ensures counter_in < counter <= counter_in + 4*BudgetRelabelStep(n)
{
  relabel_bounds(n);
  ghost var bound := RelabelSizeBound(n);
  ghost var setContext := SetContext(weight, bound);
  ghost var mapContext := MapContext(weight, NatBits, bound);
  remaining.within_bound(labels, setContext);
  var item:Set<T>;
  item, counter := remaining.Pick(counter_in, setContext);
  nat_bits_linear_bound(count);
  assert NatBits(count) <= n;
  ids.u_volume_bound(n, n);
  ids.u_size_bound(n*(1+n), n, weight, NatBits);
  idsOut, counter := ids.Insert(item, count, counter, mapContext);
  remainingOut, counter := remaining.Remove(item, counter, setContext);
  countOut, counter := remainingOut.Count(counter, setContext);
  assert InjectiveMap(idsOut.Model()) by {
    forall a, b | a in idsOut.Model() && b in idsOut.Model() && idsOut.Model()[a] == idsOut.Model()[b]
      ensures a == b
    {
      if a == item.Model() && b != item.Model() {
        assert idsOut.Model()[b] == ids.Model()[b] > count == idsOut.Model()[a];
      } else if b == item.Model() && a != item.Model() {
        assert idsOut.Model()[a] == ids.Model()[a] > count == idsOut.Model()[b];
      }
    }
  }
}

// One iteration of `RelabelSetSet`.
method RelabelSetSetStep<T(!new)>(
    items:SetSet<T>, remaining:SetSet<T>, result:Set<nat>, ids:Map_Set_T<T, nat>,
    ghost weight:T -> nat, ghost n:nat, ghost counter_in:nat)
    returns (remainingOut:SetSet<T>, resultOut:Set<nat>, empty:bool, ghost counter:nat)
  // Progress in
  requires remaining.Model() != {}
  // Representation in
  requires 1 <= n && items.Valid() && items.SizeBound(weight) <= n
  requires remaining.Within(items)
  requires result.DefaultUniverse()
  requires result.Cardinality() <= items.Cardinality() - remaining.Cardinality()
  requires result.ULeafBits(NatBits) <= n
  requires ids.Valid() && ids.SizeBound(weight, NatBits) <= RelabelSizeBound(n)
  // State in
  requires items.Model() <= ids.Model().Keys
  requires forall item | item in ids.Model() :: NatBits(ids.Model()[item]) <= n
  requires result.Model() == ImageMap_set(items.Model() - remaining.Model(), ids.Model())
  // Progress out
  ensures empty == (remainingOut.Model() == {})
  ensures remainingOut.Cardinality() == remaining.Cardinality() - 1
  // Representation out
  ensures remainingOut.Within(items)
  ensures resultOut.DefaultUniverse()
  ensures resultOut.Cardinality() <= items.Cardinality() - remainingOut.Cardinality()
  ensures resultOut.ULeafBits(NatBits) <= n
  // State out
  ensures resultOut.Model() == ImageMap_set(items.Model() - remainingOut.Model(), ids.Model())
  // Cost
  ensures counter_in < counter <= counter_in + 5*BudgetRelabelStep(n)
{
  relabel_bounds(n);
  ghost var bound := RelabelSizeBound(n);
  ghost var setContext := SetContext(weight, bound);
  ghost var natSetContext := SetContext(NatBits, bound);
  ghost var mapContext := MapContext(weight, NatBits, bound);
  remaining.within_bound(items, setContext);
  var item:Set<T>;
  item, counter := remaining.Pick(counter_in, setContext);
  var id:nat;
  id, counter := ids.Get(item, counter, mapContext);
  result.u_size_bound(n, n, NatBits);
  resultOut, counter := result.Add(id, counter, natSetContext);
  remainingOut, counter := remaining.Remove(item, counter, setContext);
  empty, counter := remainingOut.IsEmpty(counter, setContext);
  assert resultOut.Model() == ImageMap_set(items.Model() - remainingOut.Model(), ids.Model()) by {
    assert items.Model() - remainingOut.Model() == (items.Model() - remaining.Model()) + {item.Model()};
  }
}

// One iteration of `RelabelSetSetSet`.
method RelabelSetSetSetStep<T(!new)>(
    families:SetSetSet<T>, remaining:SetSetSet<T>, result:SetSet<nat>, ids:Map_Set_T<T, nat>,
    ghost weight:T -> nat, ghost n:nat, ghost counter_in:nat)
    returns (remainingOut:SetSetSet<T>, resultOut:SetSet<nat>, empty:bool, ghost counter:nat)
  // Progress in
  requires remaining.Model() != {}
  // Representation in
  requires 1 <= n && families.Valid() && families.SizeBound(weight) <= n
  requires remaining.Within(families)
  requires result.DefaultUniverse()
  requires result.Cardinality() <= families.Cardinality() - remaining.Cardinality()
  requires result.UCardinality1() <= n && result.ULeafBits(NatBits) <= n
  requires ids.Valid() && ids.SizeBound(weight, NatBits) <= RelabelSizeBound(n)
  // State in
  requires forall s | s in families.Model() :: s <= ids.Model().Keys
  requires forall item | item in ids.Model() :: NatBits(ids.Model()[item]) <= n
  requires result.Model() == (set s | s in families.Model() - remaining.Model() :: ImageMap_set(s, ids.Model()))
  // Progress out
  ensures empty == (remainingOut.Model() == {})
  ensures remainingOut.Cardinality() == remaining.Cardinality() - 1
  // Representation out
  ensures remainingOut.Within(families)
  ensures resultOut.DefaultUniverse()
  ensures resultOut.Cardinality() <= families.Cardinality() - remainingOut.Cardinality()
  ensures resultOut.UCardinality1() <= n && resultOut.ULeafBits(NatBits) <= n
  // State out
  ensures resultOut.Model() == (set s | s in families.Model() - remainingOut.Model() :: ImageMap_set(s, ids.Model()))
  // Cost
  ensures counter_in < counter <= counter_in + BudgetRelabelSetSetSetStep(n)
{
  reveal BudgetRelabelSetSetSetStep();
  relabel_bounds(n);
  ghost var bound := RelabelSizeBound(n);
  ghost var setContext := SetContext(weight, bound);
  ghost var natSetContext := SetContext(NatBits, bound);
  remaining.within_bound(families, setContext);
  var member:SetSet<T>;
  member, counter := remaining.Pick(counter_in, setContext);
  var rMember:Set<nat>;
  rMember, counter := RelabelSetSet(member, ids, weight, n, counter);
  result.u_volume_bound(n, n);
  result.u_size_bound(n*(1+n), n, NatBits);
  resultOut, counter := result.Add(rMember, counter, natSetContext);
  remainingOut, counter := remaining.Remove(member, counter, setContext);
  empty, counter := remainingOut.IsEmpty(counter, setContext);
  assert resultOut.Model() == (set s | s in families.Model() - remainingOut.Model() :: ImageMap_set(s, ids.Model())) by {
    assert families.Model() - remainingOut.Model() == (families.Model() - remaining.Model()) + {member.Model()};
  }
}

// One iteration of `RelabelAnswers` (`Map_Set_T<T, bool>` -> `Map<nat, bool>`).
method RelabelAnswersStep<T(!new)>(
    candidate:Map_Set_T<T, bool>, remaining:Map_Set_T<T, bool>, result:Map<nat, bool>, ids:Map_Set_T<T, nat>,
    ghost weight:T -> nat, ghost n:nat, ghost counter_in:nat)
    returns (remainingOut:Map_Set_T<T, bool>, resultOut:Map<nat, bool>, empty:bool, ghost counter:nat)
  // Progress in
  requires remaining.Model() != map[]
  // Representation in
  requires 1 <= n && candidate.Valid() && candidate.SizeBound(weight, BoolBits) <= n
  requires remaining.Within(candidate)
  requires result.DefaultUniverse()
  requires result.Cardinality() <= candidate.Cardinality() - remaining.Cardinality()
  requires result.ULeafBits(NatBits, BoolBits) <= n
  requires ids.Valid() && ids.SizeBound(weight, NatBits) <= RelabelSizeBound(n)
  // State in
  requires InjectiveMap(ids.Model()) && candidate.Model().Keys <= ids.Model().Keys
  requires forall item | item in ids.Model() :: NatBits(ids.Model()[item]) <= n
  requires result.Model().Keys == ImageMap_set(candidate.Model().Keys - remaining.Model().Keys, ids.Model())
  requires forall q | q in candidate.Model().Keys - remaining.Model().Keys ::
    ids.Model()[q] in result.Model() && result.Model()[ids.Model()[q]] == candidate.Model()[q]
  // Progress out
  ensures empty == (remainingOut.Model() == map[])
  ensures remainingOut.Cardinality() == remaining.Cardinality() - 1
  // Representation out
  ensures remainingOut.Within(candidate)
  ensures resultOut.DefaultUniverse()
  ensures resultOut.Cardinality() <= candidate.Cardinality() - remainingOut.Cardinality()
  ensures resultOut.ULeafBits(NatBits, BoolBits) <= n
  // State out
  ensures resultOut.Model().Keys == ImageMap_set(candidate.Model().Keys - remainingOut.Model().Keys, ids.Model())
  ensures forall q | q in candidate.Model().Keys - remainingOut.Model().Keys ::
    ids.Model()[q] in resultOut.Model() && resultOut.Model()[ids.Model()[q]] == candidate.Model()[q]
  // Cost
  ensures counter_in < counter <= counter_in + 6*BudgetRelabelStep(n)
{
  relabel_bounds(n);
  ghost var bound := RelabelSizeBound(n);
  ghost var candContext := MapContext(weight, BoolBits, bound);
  ghost var idsContext := MapContext(weight, NatBits, bound);
  ghost var outContext := MapContext(NatBits, BoolBits, bound);
  remaining.within_bound(candidate, candContext);
  var q:Set<T>;
  q, counter := remaining.PickKey(counter_in, candContext);
  var answer:bool;
  answer, counter := remaining.Get(q, counter, candContext);
  var id:nat;
  id, counter := ids.Get(q, counter, idsContext);
  result.u_size_bound(n, n, NatBits, BoolBits);
  resultOut, counter := result.Insert(id, answer, counter, outContext);
  remainingOut, counter := remaining.Remove(q, counter, candContext);
  empty, counter := remainingOut.IsEmpty(counter, candContext);
  assert candidate.Model().Keys - remainingOut.Model().Keys ==
    (candidate.Model().Keys - remaining.Model().Keys) + {q.Model()};
  forall q0 | q0 in candidate.Model().Keys - remainingOut.Model().Keys
    ensures ids.Model()[q0] in resultOut.Model() && resultOut.Model()[ids.Model()[q0]] == candidate.Model()[q0]
  {
    if q0 != q.Model() {
      assert ids.Model()[q0] != id;
    }
  }
}

// One iteration of `RelabelCandidateTable`.
method {:isolate_assertions} RelabelCandidateTableStep<T(!new), R(==)>(
    table:Map_MapSet_T<T, bool, R>, remaining:Map_MapSet_T<T, bool, R>,
    result:Map_Map_T<nat, bool, R>, ids:Map_Set_T<T, nat>,
    ghost weight:T -> nat, ghost valueWeight:R -> nat, ghost n:nat, ghost counter_in:nat)
    returns (remainingOut:Map_MapSet_T<T, bool, R>, resultOut:Map_Map_T<nat, bool, R>, empty:bool, ghost counter:nat)
  // Progress in
  requires remaining.Model() != map[]
  // Representation in
  requires 1 <= n && table.Valid() && table.SizeBound(weight, BoolBits, valueWeight) <= n
  requires remaining.Within(table)
  requires result.DefaultUniverse()
  requires result.Cardinality() <= table.Cardinality() - remaining.Cardinality()
  requires result.UCardinalityKeys() <= n
  requires result.ULeafBits(NatBits, BoolBits, valueWeight) <= n
  requires ids.Valid() && ids.SizeBound(weight, NatBits) <= RelabelSizeBound(n)
  // State in
  requires InjectiveMap(ids.Model())
  requires forall c | c in table.Model().Keys :: c.Keys <= ids.Model().Keys
  requires forall item | item in ids.Model() :: NatBits(ids.Model()[item]) <= n
  requires RelabelCandidateTableMatches(table.Model(), remaining.Model(), result.Model(), ids.Model())
  // Progress out
  ensures empty == (remainingOut.Model() == map[])
  ensures remainingOut.Cardinality() == remaining.Cardinality() - 1
  // Representation out
  ensures remainingOut.Within(table)
  ensures resultOut.DefaultUniverse()
  ensures resultOut.Cardinality() <= table.Cardinality() - remainingOut.Cardinality()
  ensures resultOut.UCardinalityKeys() <= n
  ensures resultOut.ULeafBits(NatBits, BoolBits, valueWeight) <= n
  // State out
  ensures RelabelCandidateTableMatches(table.Model(), remainingOut.Model(), resultOut.Model(), ids.Model())
  // Cost
  ensures counter_in < counter <= counter_in + BudgetRelabelCandidateTableStep(n)
{
  reveal BudgetRelabelCandidateTableStep();
  relabel_bounds(n);
  ghost var bound := RelabelSizeBound(n);
  ghost var tableContext := NestedMapContext(weight, BoolBits, valueWeight, bound);
  ghost var outContext := NestedMapContext(NatBits, BoolBits, valueWeight, bound);
  remaining.within_bound(table, tableContext);
  var candidate:Map_Set_T<T, bool>;
  candidate, counter := remaining.PickKey(counter_in, tableContext);
  var value:R;
  value, counter := remaining.Get(candidate, counter, tableContext);
  var rCandidate:Map<nat, bool>;
  rCandidate, counter := RelabelAnswers(candidate, ids, weight, n, counter);
  result.u_volume_bound(n, n);
  result.u_size_bound(n*(1+n), n, NatBits, BoolBits, valueWeight);
  assert rCandidate.Size(NatBits, BoolBits) + valueWeight(value) <= bound;
  resultOut, counter := result.Insert(rCandidate, value, counter, outContext);
  remainingOut, counter := remaining.Remove(candidate, counter, tableContext);
  empty, counter := remainingOut.IsEmpty(counter, tableContext);
  assert RelabelCandidateTableMatches(table.Model(), remainingOut.Model(), resultOut.Model(), ids.Model()) by {
    reveal RelabelCandidateTableMatches();
    var done := table.Model().Keys - remaining.Model().Keys;
    var f := ids.Model();
    var key := rCandidate.Model();
    assert table.Model().Keys - remainingOut.Model().Keys == done + {candidate.Model()};
    assert RelabelCandidateSet(done + {candidate.Model()}, f) == result.Model().Keys + {key};
    forall c | c in done
      ensures RelabelCandidate(c, f) != key
    {
      if RelabelCandidate(c, f) == key {
        relabel_candidate_injective(c, candidate.Model(), f);
      }
    }
  }
}

// Supporting predicate and lemmas

ghost predicate {:opaque} RelabelCandidateTableMatches<A, B, R>(
    table:map<Candidate<A>, R>, remaining:map<Candidate<A>, R>,
    result:map<Candidate<B>, R>, f:map<A, B>)
  requires InjectiveMap(f)
  requires forall c | c in table.Keys :: c.Keys <= f.Keys
{
  result.Keys == RelabelCandidateSet(table.Keys - remaining.Keys, f) &&
  forall c | c in table.Keys - remaining.Keys ::
    RelabelCandidate(c, f) in result && result[RelabelCandidate(c, f)] == table[c]
}

lemma relabel_candidate_table_matches_init<A, B, R>(table:map<Candidate<A>, R>, f:map<A, B>)
  requires InjectiveMap(f)
  requires forall c | c in table.Keys :: c.Keys <= f.Keys
  ensures RelabelCandidateTableMatches(table, table, map[], f)
{
  reveal RelabelCandidateTableMatches();
}

lemma relabel_candidate_table_matches_done<A, B, R>(
    table:map<Candidate<A>, R>, remaining:map<Candidate<A>, R>,
    actual:map<Candidate<B>, R>, f:map<A, B>)
  requires InjectiveMap(f) && remaining == map[]
  requires forall c | c in table.Keys :: c.Keys <= f.Keys
  requires RelabelCandidateTableMatches(table, remaining, actual, f)
  ensures actual == RelabelCandidateMap(table, f)
{
  reveal RelabelCandidateTableMatches();
  difference_empty_set(table.Keys, remaining.Keys);
  var expected := RelabelCandidateMap(table, f);
  assert actual.Keys == expected.Keys;
  forall c' | c' in actual.Keys ensures actual[c'] == expected[c'] {
    var c :| c in table.Keys && RelabelCandidate(c, f) == c';
    assert actual[c'] == table[c] == expected[c'];
  }
}
