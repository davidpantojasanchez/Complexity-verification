include "../Budgets/CDPCBudgets.dfy"
include "../Problems/CDPCRepresentation.dfy"
include "../Problems/SetSystemRepresentation.dfy"
include "../Arithmetic/CostedArithmetic.dfy"
include "../Problems/SetCover.dfy"
include "../Problems/CDPC.dfy"
include "../Reductions/ReductionSetCoverToCDPC.dfy"
include "../Arithmetic/BitLengths.dfy"
include "../Foundations/CollectionLaws.dfy"
include "../Foundations/LoopCosts.dfy"
include "../Collections/ConcreteSet.dfy"
include "../Collections/ConcreteMap.dfy"

/*
To prove the NP-hardness of CDPC, we have:
(1) Mathematically reduced the known NP-hard problem Set Cover to CDPC.
(2) Demonstrated that the transformation used in the reduction is polynomial.
(3) Demonstrated that the result of the transformation is polynomial.
Note that one could argue that (3) is redundant because (2) implies (3).
Still, we have chosen to prove (3) independently for completeness.
(1) is proven in ReductionSetCoverToCDPC.dfy.
(2) is partly* proven with TransformSetCoverToCDPC, which implements the defined
mathematical reduction in a time bounded by BudgetTransformSetCoverToCDPC.
(3) is partly* proven with TransformSetCoverToCDPC, which bounds the size of the
resulting problem with BudgetSetCoverToCDPCOutputSize.
*Similarly to the rest of the polynomiality proofs, these bounding functions are
proven polynomial in CDPCBudgets.dfy.
*/

// Transformation method that implements the mathematical reduction defined in ReductionSetCoverToCDPC.dfy.
method {:isolate_assertions} TransformSetCoverToCDPC<T(!new)>(instance:SetSystemInstance<T>, ghost weight:T -> nat)
    returns (r:CDPCSetInstance<T>, ghost counter:nat)
  // Representation in
  requires instance.universe.DefaultUniverse() && instance.sets.DefaultUniverse()
  // State in
  requires SetCoverValidInstance(instance.Model())
  // Representation out
  ensures r.questions.Valid() && r.fitness.Valid() && r.multiplicity.Valid() && r.privateQuestions.Valid()
  ensures r.Size(weight) <= BudgetSetCoverToCDPCOutputSize(instance.Size(weight))
  // State out
  ensures r.Model() == SetCoverToCDPC(instance.Model())
  ensures CDPCValidInstance(r.Model())
  // Cost
  ensures 0 < counter <= BudgetTransformSetCoverToCDPC(instance.Size(weight))
{
  var U, S, k := instance.universe, instance.sets, instance.k;
  subset_cardinality_bound_setset(S.Universe(), U.Model());
  S.u_cardinality1_bound(U.Cardinality());
  ghost var n := U.Cardinality()+S.Cardinality()+1;
  ghost var bits := CDPCConstructionLeafBound(U, S, k, weight);
  nat_bits_monotonic(n, CDPCConstructionValueBound(n));
  var source:SetSet<T>;
  var privateQuestion:Set<T>;
  var cardinalityS:nat;
  source, privateQuestion, cardinalityS, counter := PrepareSourceSets(S, weight, n, bits, 0);
  nat_bits_monotonic(cardinalityS, n);
  assert CostLessEqualNat(cardinalityS, k) <= 1+2*bits;
  var trivial:bool;
  trivial, counter := LessEqualNat(cardinalityS, k, counter);
  assert counter <= 4*BudgetCDPCConstructionPrimitive(n, bits);
  if trivial {
    r, counter := HandlePositiveCase(privateQuestion, weight, n, bits, counter);
  } else {
    assert SetCoverValidInstance(SetSystemModel(U.Model(), source.Model(), k)) by {
      set_cover_without_empty(U.Model(), S.Model(), k);
    }
    r, counter := HandleNontrivialCase(U, source, privateQuestion, cardinalityS, k, weight, n, bits, counter);
  }
  assert 0 < counter <= BudgetTransformSetCoverToCDPCPhase(n, bits);
  transform_set_cover_to_cdpc_input_bound(instance, weight);
  transform_set_cover_to_cdpc_output_size_bound(instance, r, weight, n, bits);
}

// Remove the empty set, reserve it as the private question and count S
method PrepareSourceSets<T(!new)>(S:SetSet<T>, ghost weight:T -> nat, ghost n:nat, ghost bits:nat, ghost counter_in:nat)
    returns (noemptyS:SetSet<T>, privateQuestion:Set<T>, cardinalityS:nat, ghost counter:nat)
  requires 1 <= n && NatBits(CDPCConstructionValueBound(n)) <= bits
  requires S.ULeafBits(weight) <= bits
  requires S.UCardinality() <= n && S.UCardinality1() <= n
  requires S.Valid()
  ensures noemptyS.Valid()
  ensures noemptyS.Cardinality() <= S.Cardinality()
  ensures noemptyS.UCardinality() <= S.UCardinality()
  ensures noemptyS.UVolumeBound1() <= S.UVolumeBound1()
  ensures privateQuestion.Valid() && privateQuestion.UVolumeBound() == 0
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetPrepareSourceSets(n, bits)
  ensures cardinalityS == noemptyS.Cardinality()
  ensures noemptyS.Model() == S.Model()-{{}}
  ensures privateQuestion.Model() == {}
  ensures noemptyS.ULeafBits(weight) <= bits
  ensures privateQuestion.ULeafBits(weight) <= bits
{
  S.u_volume_bound(n, n);
  ghost var context := SetContext(weight, CDPCConstructionSizeBound(n, bits));
  cdpc_construction_bounds(n, bits);
  privateQuestion, counter := NewSet(counter_in);
  noemptyS, counter := S.Remove(privateQuestion, counter, context);
  cardinalityS, counter := noemptyS.Count(counter, context);
}

method AddPrivateQuestion<T(!new)>(
    S:SetSet<T>, privateQuestion:Set<T>, ghost weight:T -> nat, ghost n:nat, ghost bits:nat, ghost counter_in:nat)
    returns (questions:SetSet<T>, ghost counter:nat)
  requires 1 <= n && NatBits(CDPCConstructionValueBound(n)) <= bits
  requires S.ULeafBits(weight) <= bits
  requires privateQuestion.ULeafBits(weight) <= bits
  requires S.UCardinality() < n && S.UCardinality1() <= n
  requires privateQuestion.Valid() && privateQuestion.UVolumeBound() <= n
  requires S.Valid()
  ensures questions.Valid()
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetCDPCConstructionPrimitive(n, bits)
  ensures questions.Model() == S.Model()+{privateQuestion.Model()}
  ensures questions.UCardinality() <= S.UCardinality()+1
  ensures questions.UCardinality1() <= n
  ensures questions.ULeafBits(weight) <= bits
  ensures questions.SizeBound(weight) <= CDPCConstructionSizeBound(n, bits)
{
  S.u_volume_bound(n, n);
  ghost var context := SetContext(weight, CDPCConstructionSizeBound(n, bits));
  cdpc_construction_bounds(n, bits);
  questions := S;
  questions, counter := questions.Add(privateQuestion, counter_in, context);
  questions.u_volume_bound(n, n);
  questions.u_size_bound(n*(1+n), bits, weight);
}

method BuildQuestionSets<T(!new)>(
    S:SetSet<T>, privateQuestion:Set<T>, ghost weight:T -> nat, ghost n:nat, ghost bits:nat, ghost counter_in:nat)
    returns (questions:SetSet<T>, privateQuestions:SetSet<T>, ghost counter:nat)
  requires 1 <= n && NatBits(CDPCConstructionValueBound(n)) <= bits
  requires S.ULeafBits(weight) <= bits
  requires privateQuestion.ULeafBits(weight) <= bits
  requires S.UCardinality() < n && S.UCardinality1() <= n
  requires privateQuestion.Valid() && privateQuestion.UVolumeBound() <= n
  requires S.Valid()
  ensures questions.Valid() && privateQuestions.Valid()
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetBuildQuestionSets(n, bits)
  ensures questions.Model() == S.Model()+{privateQuestion.Model()}
  ensures privateQuestions.Model() == {privateQuestion.Model()}
  ensures questions.SizeBound(weight) <= CDPCConstructionSizeBound(n, bits)
  ensures privateQuestions.SizeBound(weight) <= CDPCConstructionSizeBound(n, bits)
{
  ghost var context := SetContext(weight, CDPCConstructionSizeBound(n, bits));
  cdpc_construction_bounds(n, bits);
  questions, counter := AddPrivateQuestion(S, privateQuestion, weight, n, bits, counter_in);
  privateQuestions, counter := NewSetSet(counter);
  privateQuestions, counter := privateQuestions.Add(privateQuestion, counter, context);
  assert privateQuestions.SizeBound(weight) <= CDPCConstructionSizeBound(n, bits) by {
    privateQuestions.u_volume_bound(n, n);
    privateQuestions.u_size_bound(n*(1+n), bits, weight);
    assert privateQuestions.EntryWidth(bits) <= MapEntryWidth(bits);
  }
}

// Fixed positive CDPC instance used in the trivial case
method {:isolate_assertions} HandlePositiveCase<T(!new)>(privateQuestion:Set<T>, ghost weight:T -> nat, ghost n:nat, ghost bits:nat, ghost counter_in:nat)
    returns (r:CDPCSetInstance<T>, ghost counter:nat)
  requires 1 <= n && NatBits(CDPCConstructionValueBound(n)) <= bits
  requires privateQuestion.ULeafBits(weight) <= bits
  requires privateQuestion.Valid()
  requires privateQuestion.Model() == {}
  ensures r.questions.Valid() && r.fitness.Valid() && r.multiplicity.Valid() && r.privateQuestions.Valid()
  ensures r.questions.SizeBound(weight) <= CDPCConstructionSizeBound(n, bits)
  ensures r.privateQuestions.SizeBound(weight) <= CDPCConstructionSizeBound(n, bits)
  ensures r.fitness.SizeBound(weight, BoolBits, BoolBits) <= CDPCConstructionSizeBound(n, bits)
  ensures r.multiplicity.SizeBound(weight, BoolBits, NatBits) <= CDPCConstructionSizeBound(n, bits)
  ensures CDPCThresholdsBits(r.thresholds) <= 8*bits
  ensures r.Model() == SetCoverToCDPCPositiveInstance<T>()
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetHandlePositiveCase(n, bits)
{
  ghost var context := SetContext(weight, CDPCConstructionSizeBound(n, bits));
  ghost var mapContext := MapContext(weight, BoolBits, CDPCConstructionSizeBound(n, bits));
  ghost var fitnessContext := NestedMapContext(weight, BoolBits, BoolBits, CDPCConstructionSizeBound(n, bits));
  ghost var multiplicityContext := NestedMapContext(weight, BoolBits, NatBits, CDPCConstructionSizeBound(n, bits));
  cdpc_construction_bounds(n, bits);
  var candidate:Map_Set_T<T, bool>;
  candidate, counter := NewMap_Set_T(counter_in);
  candidate, counter := candidate.Insert(privateQuestion, false, counter, mapContext);

  var fitness:Map_MapSet_T<T, bool, bool>;
  fitness, counter := NewMap_MapSet_T(counter);
  fitness, counter := fitness.Insert(candidate, true, counter, fitnessContext);
  assert fitness.SizeBound(weight, BoolBits, BoolBits) <= CDPCConstructionSizeBound(n, bits) by {
    fitness.u_volume_bound(n, n, n);
    fitness.u_size_bound(n*(1+n*(1+n)), bits, weight, BoolBits, BoolBits);
  }

  var multiplicity:Map_MapSet_T<T, bool, nat>;
  multiplicity, counter := NewMap_MapSet_T(counter);
  multiplicity, counter := multiplicity.Insert(candidate, 1, counter, multiplicityContext);
  assert multiplicity.SizeBound(weight, BoolBits, NatBits) <= CDPCConstructionSizeBound(n, bits) by {
    multiplicity.u_volume_bound(n, n, n);
    multiplicity.u_size_bound(n*(1+n*(1+n)), bits, weight, BoolBits, NatBits);
  }

  var questions:SetSet<T>;
  questions, counter := NewSetSet(counter);
  questions, counter := questions.Add(privateQuestion, counter, context);
  assert questions.SizeBound(weight) <= CDPCConstructionSizeBound(n, bits) by {
    questions.u_volume_bound(n, n);
    questions.u_size_bound(n*(1+n), bits, weight);
    assert questions.EntryWidth(bits) <= MapEntryWidth(bits);
  }

  var privateQuestions:SetSet<T>;
  privateQuestions, counter := NewSetSet(counter);
  assert privateQuestions.SizeBound(weight) <= CDPCConstructionSizeBound(n, bits) by {
    privateQuestions.u_volume_bound(n, n);
    privateQuestions.u_size_bound(n*(1+n), bits, weight);
    assert privateQuestions.EntryWidth(bits) <= MapEntryWidth(bits);
  }
  r := CDPCSetInstance(questions, fitness, multiplicity, privateQuestions,
    CDPCThresholds(Rational(0, 1), Rational(1, 1), Rational(0, 1), Rational(1, 1)));
  assert r.Model() == SetCoverToCDPCPositiveInstance<T>();
}

// Build the multiplicity-based element, set and null candidates, private questions and thresholds.
method {:isolate_assertions} HandleNontrivialCase<T(!new)>(
    U:Set<T>, S:SetSet<T>, privateQuestion:Set<T>,
    cardinalityS:nat, k:nat, ghost weight:T -> nat, ghost n:nat, ghost bits:nat, ghost counter_in:nat)
    returns (r:CDPCSetInstance<T>, ghost counter:nat)
  // Representation in
  requires 1 <= n && NatBits(CDPCConstructionValueBound(n)) <= bits
  requires U.ULeafBits(weight) <= bits
  requires S.ULeafBits(weight) <= bits
  requires privateQuestion.ULeafBits(weight) <= bits
  requires privateQuestion.Valid() && privateQuestion.UVolumeBound() <= n
  requires U.Valid() && U.UCardinality() <= n
  requires S.Valid() && S.UCardinality() < n
  requires U.Cardinality() + S.Cardinality() < n
  requires S.UVolumeBound1() <= n
  // State in
  requires SetCoverValidInstance(SetSystemModel(U.Model(), S.Model(), k))
  requires cardinalityS == S.Cardinality() && k < cardinalityS
  requires privateQuestion.Model() == {}
  requires {} !in S.Model()
  // Representation out
  ensures r.questions.Valid() && r.fitness.Valid() && r.multiplicity.Valid() && r.privateQuestions.Valid()
  ensures r.questions.SizeBound(weight) <= CDPCConstructionSizeBound(n, bits)
  ensures r.privateQuestions.SizeBound(weight) <= CDPCConstructionSizeBound(n, bits)
  ensures r.fitness.SizeBound(weight, BoolBits, BoolBits) <= CDPCConstructionSizeBound(n, bits)
  ensures r.multiplicity.SizeBound(weight, BoolBits, NatBits) <= CDPCConstructionSizeBound(n, bits)
  ensures CDPCThresholdsBits(r.thresholds) <= 8*bits
  // State out
  ensures r.Model() == SetCoverToCDPCNontrivial(SetSystemModel(U.Model(), S.Model(), k))
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetNontrivialCase(n, bits)
{
  assert U.Model() != {} by {
    var s :| s in S.Model();
    assert s != {} && s <= U.Model();
  }
  ghost var context := SetContext(weight, CDPCConstructionSizeBound(n, bits));
  ghost var mapContext := MapContext(weight, BoolBits, CDPCConstructionSizeBound(n, bits));
  ghost var primitiveBudget := BudgetCDPCConstructionPrimitive(n, bits);
  cdpc_construction_bounds(n, bits);
  var cardinalityU:nat;
  cardinalityU, counter := U.Count(counter_in, context);
  var doubled, omega, nullMultiplicity:nat;
  doubled, counter := MultiplyNat(2, cardinalityU, counter);
  omega, counter := MultiplyNat(doubled, cardinalityS, counter);
  assert 0 < cardinalityU && 0 < cardinalityS && 0 < omega by {
    positive_nat_product_strict(2*cardinalityU, 0, cardinalityS);
  }
  nonnegative_product_monotonic(2*cardinalityU, cardinalityS, 2*n, n);
  nullMultiplicity, counter := MultiplyNat(omega, omega, counter);
  nonnegative_product_monotonic(omega, omega, 2*n*n, 2*n*n);
  assert nullMultiplicity <= CDPCConstructionValueBound(n);
  assert counter <= counter_in + 4*primitiveBudget;

  var fitness:Map_MapSet_T<T, bool, bool>;
  var multiplicity:Map_MapSet_T<T, bool, nat>;
  fitness, multiplicity, counter := BuildElementCandidates(U, S, privateQuestion, omega, weight, n, bits, counter);
  assert counter <= counter_in + 7*primitiveBudget + n*BudgetCandidateStep(n, bits);
  ghost var elementFitness := fitness.Model();
  ghost var elementMultiplicity := multiplicity.Model();
  nonnegative_product_monotonic(U.Cardinality(), omega, n, 2*n*n);

  var nullCandidate:Map_Set_T<T, bool>;
  nullCandidate, counter := BuildCandidateAnswers(S, privateQuestion, NullAnswer, weight, n, bits, counter);
  assert counter <= counter_in + 10*primitiveBudget + n*BudgetCandidateStep(n, bits) + n*BudgetQuestionStep(n, bits);
  var setBase:Map_Set_T<T, bool>;
  setBase, counter := nullCandidate.Insert(privateQuestion, true, counter, mapContext);
  assert setBase.Universe().Keys == nullCandidate.Universe().Keys;
  assert setBase.UCardinality() <= n && setBase.UCardinalityKeys() <= n && setBase.ULeafBits(weight, BoolBits) <= bits;
  setBase.u_volume_bound(n, n);
  assert setBase.USizeBound(weight, BoolBits) <= CDPCConstructionSizeBound(n, bits) - bits;
  assert counter <= counter_in + 11*primitiveBudget + n*BudgetCandidateStep(n, bits) + n*BudgetQuestionStep(n, bits);

  fitness, multiplicity, counter := BuildSetCandidates(U, S, setBase, fitness, multiplicity, omega, U.Cardinality(), weight, n, bits, counter);
  assert counter <= counter_in + 12*primitiveBudget + n*BudgetCandidateStep(n, bits) + n*BudgetQuestionStep(n, bits) + n*BudgetSetCandidateStep(n, bits);
  ghost var preNullFitness := fitness.Model();
  ghost var preNullMultiplicity := multiplicity.Model();
  fitness, multiplicity, counter := AddNullCandidate(S, nullCandidate, fitness, multiplicity, nullMultiplicity, U.Cardinality() + S.Cardinality(), weight, n, bits, counter);
  assert counter <= counter_in + 14*primitiveBudget + n*BudgetCandidateStep(n, bits) + n*BudgetQuestionStep(n, bits) + n*BudgetSetCandidateStep(n, bits);
  fitness.u_volume_bound(n, n, n);
  fitness.u_size_bound(n*(1+n*(1+n)), bits, weight, BoolBits, BoolBits);
  multiplicity.u_volume_bound(n, n, n);
  multiplicity.u_size_bound(n*(1+n*(1+n)), bits, weight, BoolBits, NatBits);
  
  var questions:SetSet<T>;
  var privateQuestions:SetSet<T>;
  questions, privateQuestions, counter := BuildQuestionSets(S, privateQuestion, weight, n, bits, counter);
  assert counter <= counter_in + 17*primitiveBudget + n*BudgetCandidateStep(n, bits) + n*BudgetQuestionStep(n, bits) + n*BudgetSetCandidateStep(n, bits);

  var privateLower, fitnessUpper:Rational;
  privateLower, fitnessUpper, counter := ComputeThresholds(
    cardinalityU, cardinalityS, k, omega, nullMultiplicity, n, counter);
  assert counter <= counter_in + 23*primitiveBudget + n*BudgetCandidateStep(n, bits) + n*BudgetQuestionStep(n, bits) + n*BudgetSetCandidateStep(n, bits);
  nat_bits_monotonic(privateLower.numerator, CDPCConstructionValueBound(n));
  nat_bits_monotonic(privateLower.denominator, CDPCConstructionValueBound(n));
  nat_bits_monotonic(fitnessUpper.numerator, CDPCConstructionValueBound(n));
  nat_bits_monotonic(fitnessUpper.denominator, CDPCConstructionValueBound(n));

  r := CDPCSetInstance(questions, fitness, multiplicity, privateQuestions,
    CDPCThresholds(privateLower, Rational(1, 1), Rational(0, 1), fitnessUpper));
  rational_unit_models();
  assert r.Model().thresholds == CDPCThresholds(
    SetCoverToCDPCPrivateLower(U.Cardinality(), S.Cardinality(), k, omega), 1.0, 0.0,
    SetCoverToCDPCFitnessUpper(S.Cardinality(), omega));
  assert r.Model().multiplicity == preNullMultiplicity[SetCoverToCDPCNullCandidate(S.Model()) := omega * omega];
  cdpc_nontrivial_model_equality(U.Model(), S.Model(), k, omega,
    elementFitness, elementMultiplicity, preNullFitness, preNullMultiplicity, r.Model());
}

// Each source element contributes multiplicity omega to its answer type.
method {:isolate_assertions} BuildElementCandidates<T(!new)>(U:Set<T>, S:SetSet<T>, privateQuestion:Set<T>, omega:nat,
    ghost weight:T -> nat, ghost n:nat, ghost bits:nat, ghost counter_in:nat)
    returns (fitness:Map_MapSet_T<T, bool, bool>, multiplicity:Map_MapSet_T<T, bool, nat>, ghost counter:nat)
  // Representation in
  requires 1 <= n && NatBits(CDPCConstructionValueBound(n)) <= bits
  requires U.ULeafBits(weight) <= bits
  requires S.ULeafBits(weight) <= bits
  requires privateQuestion.ULeafBits(weight) <= bits
  requires U.Valid() && U.UCardinality() <= n
  requires S.Valid() && S.UCardinality() < n && S.UVolumeBound1() <= n
  requires privateQuestion.Valid() && privateQuestion.UVolumeBound() <= n
  requires U.Cardinality() < n
  // State in
  requires omega <= 2*n*n
  requires privateQuestion.Model() == {} && {} !in S.Model()
  // Representation out
  ensures fitness.Valid() && multiplicity.Valid()
  ensures fitness.UCardinality() <= U.Cardinality() && multiplicity.UCardinality() <= U.Cardinality()
  ensures fitness.UCardinalityKeys() <= n && multiplicity.UCardinalityKeys() <= n
  ensures fitness.UCardinalityKeysKeys() <= n && multiplicity.UCardinalityKeysKeys() <= n
  ensures fitness.ULeafBits(weight, BoolBits, BoolBits) <= bits
  ensures multiplicity.ULeafBits(weight, BoolBits, NatBits) <= bits
  // State out
  ensures ElementPopulationMatches(U.Model(), S.Model(), omega, fitness.Model(), multiplicity.Model())
  ensures forall candidate | candidate in multiplicity.Model() :: multiplicity.Model()[candidate] <= U.Cardinality()*omega
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + 3*BudgetCDPCConstructionPrimitive(n, bits) + n*BudgetCandidateStep(n, bits)
{
  ghost var context := SetContext(weight, CDPCConstructionSizeBound(n, bits));
  cdpc_construction_bounds(n, bits);
  fitness, counter := NewMap_MapSet_T(counter_in);
  multiplicity, counter := NewMap_MapSet_T(counter);

  var remainingElements:Set<T> := U;
  var remainingElementsEmpty:bool;
  remainingElementsEmpty, counter := remainingElements.IsEmpty(counter, context);
  assert ElementPopulationMatches(U.Model() - remainingElements.Model(), S.Model(), omega, fitness.Model(), multiplicity.Model()) by {
    assert U.Model() - remainingElements.Model() == {};
    element_population_empty(S.Model(), omega);
  }
  ghost var counter_start_loop := counter;
  linear_loop_budget_zero(counter_start_loop, BudgetCandidateStep(n, bits));
  while !remainingElementsEmpty
    // Progress
    decreases remainingElements.Cardinality()
    invariant remainingElementsEmpty == (remainingElements.Model() == {})
    // Representation
    invariant remainingElements.Within(U)
    invariant fitness.Valid() && multiplicity.Valid()
    invariant fitness.UCardinality() <= U.Cardinality() - remainingElements.Cardinality()
    invariant multiplicity.UCardinality() <= U.Cardinality() - remainingElements.Cardinality()
    invariant fitness.UCardinalityKeys() <= n && multiplicity.UCardinalityKeys() <= n
    invariant fitness.UCardinalityKeysKeys() <= n && multiplicity.UCardinalityKeysKeys() <= n
    invariant fitness.ULeafBits(weight, BoolBits, BoolBits) <= bits
    invariant multiplicity.ULeafBits(weight, BoolBits, NatBits) <= bits
    // State
    invariant ElementPopulationMatches(U.Model() - remainingElements.Model(), S.Model(), omega, fitness.Model(), multiplicity.Model())
    // Cost
    invariant counter_in < counter
    invariant counter <= LinearLoopBudget(counter_start_loop, BudgetCandidateStep(n, bits), U.Cardinality() - remainingElements.Cardinality())
  {
    linear_loop_budget_step(counter_start_loop, BudgetCandidateStep(n, bits), U.Cardinality() - remainingElements.Cardinality());
    remainingElements, fitness, multiplicity, remainingElementsEmpty, counter :=
      AddElementCandidate(U, remainingElements, fitness, multiplicity, S, privateQuestion, omega,
        U.Cardinality() - remainingElements.Cardinality(), weight, n, bits, counter);
  }
  linear_loop_budget_bound(counter_start_loop, BudgetCandidateStep(n, bits), U.Cardinality(), n);
  difference_empty_set(U.Model(), remainingElements.Model());
  element_population_bound(U.Model(), S.Model(), omega, fitness.Model(), multiplicity.Model());
}

// Add a candidate type for every set in S, with multiplicity 1, derived from setBase.
method {:isolate_assertions} BuildSetCandidates<T(!new)>(U:Set<T>, S:SetSet<T>, setBase:Map_Set_T<T, bool>,
    fitness_in:Map_MapSet_T<T, bool, bool>, multiplicity_in:Map_MapSet_T<T, bool, nat>,
    ghost omega:nat, ghost population:nat, ghost weight:T -> nat, ghost n:nat, ghost bits:nat, ghost counter_in:nat)
    returns (fitness:Map_MapSet_T<T, bool, bool>, multiplicity:Map_MapSet_T<T, bool, nat>, ghost counter:nat)
  // Representation in
  requires 1 <= n && NatBits(CDPCConstructionValueBound(n)) <= bits
  requires S.ULeafBits(weight) <= bits
  requires setBase.Valid() && setBase.UCardinality() <= n && setBase.UCardinalityKeys() <= n
  requires setBase.ULeafBits(weight, BoolBits) <= bits
  requires setBase.USizeBound(weight, BoolBits) <= CDPCConstructionSizeBound(n, bits) - bits
  requires fitness_in.ULeafBits(weight, BoolBits, BoolBits) <= bits
  requires multiplicity_in.ULeafBits(weight, BoolBits, NatBits) <= bits
  requires S.Valid() && S.UCardinality() < n && S.UVolumeBound1() <= n
  requires population + S.Cardinality() < n
  requires fitness_in.Valid() && multiplicity_in.Valid()
  requires fitness_in.UCardinality() <= population && multiplicity_in.UCardinality() <= population
  requires fitness_in.UCardinalityKeys() <= n && multiplicity_in.UCardinalityKeys() <= n
  requires fitness_in.UCardinalityKeysKeys() <= n && multiplicity_in.UCardinalityKeysKeys() <= n
  // State in
  requires {} !in S.Model()
  requires setBase.Model() == SetCoverToCDPCNullCandidate(S.Model())[{} := true]
  requires ElementPopulationMatches(U.Model(), S.Model(), omega, fitness_in.Model(), multiplicity_in.Model())
  requires forall candidate | candidate in multiplicity_in.Model() :: multiplicity_in.Model()[candidate] <= CDPCConstructionValueBound(n)
  // Representation out
  ensures fitness.Valid() && multiplicity.Valid()
  ensures fitness.UCardinality() <= population + S.Cardinality()
  ensures multiplicity.UCardinality() <= population + S.Cardinality()
  ensures fitness.UCardinalityKeys() <= n && multiplicity.UCardinalityKeys() <= n
  ensures fitness.UCardinalityKeysKeys() <= n && multiplicity.UCardinalityKeysKeys() <= n
  ensures fitness.ULeafBits(weight, BoolBits, BoolBits) <= bits
  ensures multiplicity.ULeafBits(weight, BoolBits, NatBits) <= bits
  // State out
  ensures SetPopulationMatches(S.Model(), S.Model(), multiplicity_in.Model(), fitness.Model(), multiplicity.Model())
  ensures forall candidate | candidate in multiplicity.Model() :: multiplicity.Model()[candidate] <= CDPCConstructionValueBound(n)
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetCDPCConstructionPrimitive(n, bits) + n*BudgetSetCandidateStep(n, bits)
{
  ghost var context := SetContext(weight, CDPCConstructionSizeBound(n, bits));
  cdpc_construction_bounds(n, bits);
  fitness := fitness_in;
  multiplicity := multiplicity_in;
  S.u_volume_bound(n, n);
  var remainingSelectedQuestions:SetSet<T> := S;
  var remainingSelectedQuestionsEmpty:bool;
  remainingSelectedQuestionsEmpty, counter := remainingSelectedQuestions.IsEmpty(counter_in, context);
  assert SetPopulationMatches(S.Model(), S.Model() - remainingSelectedQuestions.Model(), multiplicity_in.Model(), fitness.Model(), multiplicity.Model()) by {
    assert S.Model() - remainingSelectedQuestions.Model() == {};
    set_population_empty(U.Model(), S.Model(), omega, fitness_in.Model(), multiplicity_in.Model());
  }
  ghost var setStart := counter;
  linear_loop_budget_zero(setStart, BudgetSetCandidateStep(n, bits));
  while !remainingSelectedQuestionsEmpty
    // Progress
    decreases remainingSelectedQuestions.Cardinality()
    invariant remainingSelectedQuestionsEmpty == (remainingSelectedQuestions.Model() == {})
    // Representation
    invariant remainingSelectedQuestions.Within(S)
    invariant fitness.Valid() && multiplicity.Valid()
    invariant fitness.UCardinality() <= population + S.Cardinality() - remainingSelectedQuestions.Cardinality()
    invariant multiplicity.UCardinality() <= population + S.Cardinality() - remainingSelectedQuestions.Cardinality()
    invariant fitness.UCardinalityKeys() <= n && multiplicity.UCardinalityKeys() <= n
    invariant fitness.UCardinalityKeysKeys() <= n && multiplicity.UCardinalityKeysKeys() <= n
    invariant fitness.ULeafBits(weight, BoolBits, BoolBits) <= bits
    invariant multiplicity.ULeafBits(weight, BoolBits, NatBits) <= bits
    // State
    invariant SetPopulationMatches(S.Model(), S.Model() - remainingSelectedQuestions.Model(), multiplicity_in.Model(), fitness.Model(), multiplicity.Model())
    invariant forall candidate | candidate in multiplicity.Model() :: multiplicity.Model()[candidate] <= CDPCConstructionValueBound(n)
    // Cost
    invariant counter_in < counter
    invariant counter <= LinearLoopBudget(setStart, BudgetSetCandidateStep(n, bits), S.Cardinality() - remainingSelectedQuestions.Cardinality())
  {
    linear_loop_budget_step(setStart, BudgetSetCandidateStep(n, bits), S.Cardinality() - remainingSelectedQuestions.Cardinality());
    remainingSelectedQuestions, fitness, multiplicity, remainingSelectedQuestionsEmpty, counter :=
      AddSetCandidate(remainingSelectedQuestions, setBase, fitness, multiplicity, S,
        multiplicity_in.Model(), weight, n, bits, counter);
  }
  linear_loop_budget_bound(setStart, BudgetSetCandidateStep(n, bits), S.Cardinality(), n);
  difference_empty_set(S.Model(), remainingSelectedQuestions.Model());
}

// Insert the precomputed null candidate with multiplicity omega^2.
method {:isolate_assertions} AddNullCandidate<T(!new)>(S:SetSet<T>, nullCandidate:Map_Set_T<T, bool>,
    fitness_in:Map_MapSet_T<T, bool, bool>, multiplicity_in:Map_MapSet_T<T, bool, nat>,
    nullMultiplicity:nat, ghost population:nat, ghost weight:T -> nat, ghost n:nat, ghost bits:nat, ghost counter_in:nat)
    returns (fitness:Map_MapSet_T<T, bool, bool>,
             multiplicity:Map_MapSet_T<T, bool, nat>, ghost counter:nat)
  // Representation in
  requires 1 <= n && NatBits(CDPCConstructionValueBound(n)) <= bits
  requires nullCandidate.Valid() && nullCandidate.UCardinality() <= n && nullCandidate.UCardinalityKeys() <= n
  requires nullCandidate.ULeafBits(weight, BoolBits) <= bits
  requires nullCandidate.USizeBound(weight, BoolBits) <= CDPCConstructionSizeBound(n, bits) - bits
  requires fitness_in.ULeafBits(weight, BoolBits, BoolBits) <= bits
  requires multiplicity_in.ULeafBits(weight, BoolBits, NatBits) <= bits
  requires population < n
  requires fitness_in.Valid() && multiplicity_in.Valid()
  requires fitness_in.UCardinality() <= population && multiplicity_in.UCardinality() <= population
  requires fitness_in.UCardinalityKeys() <= n && multiplicity_in.UCardinalityKeys() <= n
  requires fitness_in.UCardinalityKeysKeys() <= n && multiplicity_in.UCardinalityKeysKeys() <= n
  // State in
  requires nullCandidate.Model() == SetCoverToCDPCNullCandidate(S.Model())
  requires forall candidate | candidate in multiplicity_in.Model() :: multiplicity_in.Model()[candidate] <= CDPCConstructionValueBound(n)
  requires nullMultiplicity <= CDPCConstructionValueBound(n)
  // Representation out
  ensures fitness.Valid() && multiplicity.Valid()
  ensures fitness.UCardinality() <= population + 1
  ensures multiplicity.UCardinality() <= population + 1
  ensures fitness.UCardinalityKeys() <= n && multiplicity.UCardinalityKeys() <= n
  ensures fitness.UCardinalityKeysKeys() <= n && multiplicity.UCardinalityKeysKeys() <= n
  ensures fitness.ULeafBits(weight, BoolBits, BoolBits) <= bits
  ensures multiplicity.ULeafBits(weight, BoolBits, NatBits) <= bits
  // State out
  ensures fitness.Model() == fitness_in.Model()[SetCoverToCDPCNullCandidate(S.Model()) := true]
  ensures multiplicity.Model() == multiplicity_in.Model()[SetCoverToCDPCNullCandidate(S.Model()) := nullMultiplicity]
  ensures forall candidate | candidate in multiplicity.Model() :: multiplicity.Model()[candidate] <= CDPCConstructionValueBound(n)
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + 2*BudgetCDPCConstructionPrimitive(n, bits)
{
  ghost var fitnessContext := NestedMapContext(weight, BoolBits, BoolBits, CDPCConstructionSizeBound(n, bits));
  ghost var multiplicityContext := NestedMapContext(weight, BoolBits, NatBits, CDPCConstructionSizeBound(n, bits));
  cdpc_construction_bounds(n, bits);
  fitness_in.u_volume_bound(n, n, n);
  multiplicity_in.u_volume_bound(n, n, n);
  fitness, counter := fitness_in.Insert(nullCandidate, true, counter_in, fitnessContext);
  nat_bits_monotonic(nullMultiplicity, CDPCConstructionValueBound(n));
  multiplicity, counter := multiplicity_in.Insert(nullCandidate, nullMultiplicity, counter, multiplicityContext);
}

// Build one element's answer map and add its multiplicity, merging coincident candidates.
method {:isolate_assertions} AddElementCandidate<T(!new)>(
    U:Set<T>,
    remainingElements_in:Set<T>,
    fitness_in:Map_MapSet_T<T, bool, bool>,
    multiplicity_in:Map_MapSet_T<T, bool, nat>,
    S:SetSet<T>,
    privateQuestion:Set<T>,
    omega:nat, ghost processed:nat,
    ghost weight:T -> nat, ghost n:nat, ghost bits:nat, ghost counter_in:nat)
    returns (remainingElements:Set<T>,
             fitness:Map_MapSet_T<T, bool, bool>,
             multiplicity:Map_MapSet_T<T, bool, nat>,
             remainingElementsEmpty:bool,
             ghost counter:nat)
  // Progress in
  requires remainingElements_in.Model() != {}
  // Representation in
  requires 1 <= n && NatBits(CDPCConstructionValueBound(n)) <= bits
  requires U.Valid() && U.UCardinality() <= n && U.ULeafBits(weight) <= bits
  requires remainingElements_in.Within(U)
  requires fitness_in.ULeafBits(weight, BoolBits, BoolBits) <= bits
  requires multiplicity_in.ULeafBits(weight, BoolBits, NatBits) <= bits
  requires S.ULeafBits(weight) <= bits
  requires privateQuestion.ULeafBits(weight) <= bits
  requires privateQuestion.Valid() && privateQuestion.UVolumeBound() <= n
  requires fitness_in.Valid() && multiplicity_in.Valid()
  requires S.Valid() && S.UCardinality() < n && S.UVolumeBound1() <= n
  requires fitness_in.UCardinality() < n && multiplicity_in.UCardinality() < n
  requires fitness_in.UCardinalityKeys() <= n && multiplicity_in.UCardinalityKeys() <= n
  requires fitness_in.UCardinalityKeysKeys() <= n && multiplicity_in.UCardinalityKeysKeys() <= n
  // State in
  requires privateQuestion.Model() == {} && {} !in S.Model()
  requires processed == U.Cardinality() - remainingElements_in.Cardinality()
  requires processed < n && omega <= 2*n*n
  requires ElementPopulationMatches(U.Model() - remainingElements_in.Model(), S.Model(), omega, fitness_in.Model(), multiplicity_in.Model())
  // Progress out
  ensures remainingElementsEmpty == (remainingElements.Model() == {})
  ensures remainingElements.Cardinality() == remainingElements_in.Cardinality() - 1
  // Representation out
  ensures remainingElements.Within(U)
  ensures fitness.Valid() && multiplicity.Valid()
  ensures fitness.UCardinality() <= fitness_in.UCardinality() + 1
  ensures multiplicity.UCardinality() <= multiplicity_in.UCardinality() + 1
  ensures fitness.UCardinalityKeys() <= n && multiplicity.UCardinalityKeys() <= n
  ensures fitness.UCardinalityKeysKeys() <= n && multiplicity.UCardinalityKeysKeys() <= n
  ensures fitness.ULeafBits(weight, BoolBits, BoolBits) <= bits
  ensures multiplicity.ULeafBits(weight, BoolBits, NatBits) <= bits
  // State out
  ensures ElementPopulationMatches(U.Model() - remainingElements.Model(), S.Model(), omega, fitness.Model(), multiplicity.Model())
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetCandidateStep(n, bits)
{
  ghost var context := SetContext(weight, CDPCConstructionSizeBound(n, bits));
  ghost var fitnessContext := NestedMapContext(weight, BoolBits, BoolBits, CDPCConstructionSizeBound(n, bits));
  ghost var multiplicityContext := NestedMapContext(weight, BoolBits, NatBits, CDPCConstructionSizeBound(n, bits));
  cdpc_construction_bounds(n, bits);
  remainingElements_in.within_bound(U, context);
  fitness_in.u_volume_bound(n, n, n);
  multiplicity_in.u_volume_bound(n, n, n);
  ghost var processedSet := U.Model() - remainingElements_in.Model();
  element_population_bound(processedSet, S.Model(), omega, fitness_in.Model(), multiplicity_in.Model());
  var element:T;
  element, counter := remainingElements_in.Pick(counter_in, context);
  remainingElements, counter := remainingElements_in.Remove(element, counter, context);

  var candidate:Map_Set_T<T, bool>;
  candidate, counter := BuildCandidateAnswers(S, privateQuestion, ElementAnswer(element), weight, n, bits, counter);
  assert candidate.Model() == SetCoverToCDPCElementCandidate(S.Model(), element);

  var alreadyPresent:bool;
  alreadyPresent, counter := multiplicity_in.ContainsKey(candidate, counter, multiplicityContext);
  ghost var newCount:nat;
  if alreadyPresent {
    var previousMultiplicity:nat;
    previousMultiplicity, counter := multiplicity_in.Get(candidate, counter, multiplicityContext);
    cdpc_construction_multiplicity_bound(previousMultiplicity, omega, processed, n);
    var combined:nat;
    combined, counter := AddNat(previousMultiplicity, omega, counter);
    nat_bits_monotonic(combined, CDPCConstructionValueBound(n));
    newCount := combined;
    multiplicity, counter := multiplicity_in.Insert(candidate, combined, counter, multiplicityContext);
  } else {
    nat_bits_monotonic(omega, CDPCConstructionValueBound(n));
    newCount := omega;
    multiplicity, counter := multiplicity_in.Insert(candidate, omega, counter, multiplicityContext);
  }
  fitness, counter := fitness_in.Insert(candidate, false, counter, fitnessContext);
  assert U.Model() - remainingElements.Model() == processedSet + {element};
  element_population_step(processedSet, S.Model(), element, omega, newCount,
    fitness_in.Model(), multiplicity_in.Model(), fitness.Model(), multiplicity.Model());
  remainingElements.within_bound(U, context);
  remainingElementsEmpty, counter := remainingElements.IsEmpty(counter, context);
}

// Add a unit-multiplicity set candidate derived from setBase with one Insert.
method {:isolate_assertions} AddSetCandidate<T(!new)>(
    remainingSelectedQuestions_in:SetSet<T>,
    setBase:Map_Set_T<T, bool>,
    fitness_in:Map_MapSet_T<T, bool, bool>,
    multiplicity_in:Map_MapSet_T<T, bool, nat>,
    S:SetSet<T>,
    ghost baseMultiplicity:map<Candidate<set<T>>, nat>,
    ghost weight:T -> nat, ghost n:nat, ghost bits:nat, ghost counter_in:nat)
    returns (remainingSelectedQuestions:SetSet<T>,
             fitness:Map_MapSet_T<T, bool, bool>,
             multiplicity:Map_MapSet_T<T, bool, nat>,
             remainingSelectedQuestionsEmpty:bool,
             ghost counter:nat)
  // Progress in
  requires remainingSelectedQuestions_in.Model() != {}
  // Representation in
  requires 1 <= n && NatBits(CDPCConstructionValueBound(n)) <= bits
  requires S.Valid() && S.UCardinality() < n && S.UVolumeBound1() <= n && S.ULeafBits(weight) <= bits
  requires remainingSelectedQuestions_in.Within(S)
  requires setBase.Valid() && setBase.UCardinality() <= n && setBase.UCardinalityKeys() <= n
  requires setBase.ULeafBits(weight, BoolBits) <= bits
  requires setBase.USizeBound(weight, BoolBits) <= CDPCConstructionSizeBound(n, bits) - bits
  requires fitness_in.ULeafBits(weight, BoolBits, BoolBits) <= bits
  requires multiplicity_in.ULeafBits(weight, BoolBits, NatBits) <= bits
  requires fitness_in.Valid() && multiplicity_in.Valid()
  requires fitness_in.UCardinality() < n && multiplicity_in.UCardinality() < n
  requires fitness_in.UCardinalityKeys() <= n && multiplicity_in.UCardinalityKeys() <= n
  requires fitness_in.UCardinalityKeysKeys() <= n && multiplicity_in.UCardinalityKeysKeys() <= n
  // State in
  requires {} !in S.Model()
  requires setBase.Model() == SetCoverToCDPCNullCandidate(S.Model())[{} := true]
  requires SetPopulationMatches(S.Model(), S.Model() - remainingSelectedQuestions_in.Model(),
    baseMultiplicity, fitness_in.Model(), multiplicity_in.Model())
  requires forall candidate | candidate in multiplicity_in.Model() :: multiplicity_in.Model()[candidate] <= CDPCConstructionValueBound(n)
  // Progress out
  ensures remainingSelectedQuestionsEmpty == (remainingSelectedQuestions.Model() == {})
  ensures remainingSelectedQuestions.Cardinality() == remainingSelectedQuestions_in.Cardinality() - 1
  // Representation out
  ensures remainingSelectedQuestions.Within(S)
  ensures fitness.Valid() && multiplicity.Valid()
  ensures fitness.UCardinality() <= fitness_in.UCardinality() + 1
  ensures multiplicity.UCardinality() <= multiplicity_in.UCardinality() + 1
  ensures fitness.UCardinalityKeys() <= n && multiplicity.UCardinalityKeys() <= n
  ensures fitness.UCardinalityKeysKeys() <= n && multiplicity.UCardinalityKeysKeys() <= n
  ensures fitness.ULeafBits(weight, BoolBits, BoolBits) <= bits
  ensures multiplicity.ULeafBits(weight, BoolBits, NatBits) <= bits
  // State out
  ensures SetPopulationMatches(S.Model(), S.Model() - remainingSelectedQuestions.Model(),
    baseMultiplicity, fitness.Model(), multiplicity.Model())
  ensures forall candidate | candidate in multiplicity.Model() :: multiplicity.Model()[candidate] <= CDPCConstructionValueBound(n)
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetSetCandidateStep(n, bits)
{
  ghost var context := SetContext(weight, CDPCConstructionSizeBound(n, bits));
  ghost var mapContext := MapContext(weight, BoolBits, CDPCConstructionSizeBound(n, bits));
  ghost var fitnessContext := NestedMapContext(weight, BoolBits, BoolBits, CDPCConstructionSizeBound(n, bits));
  ghost var multiplicityContext := NestedMapContext(weight, BoolBits, NatBits, CDPCConstructionSizeBound(n, bits));
  cdpc_construction_bounds(n, bits);
  S.u_volume_bound(n, n);
  remainingSelectedQuestions_in.within_bound(S, context);
  fitness_in.u_volume_bound(n, n, n);
  multiplicity_in.u_volume_bound(n, n, n);

  var selectedQuestion:Set<T>;
  selectedQuestion, counter := remainingSelectedQuestions_in.Pick(counter_in, context);
  remainingSelectedQuestions, counter := remainingSelectedQuestions_in.Remove(selectedQuestion, counter, context);

  var candidate:Map_Set_T<T, bool>;
  candidate, counter := setBase.Insert(selectedQuestion, true, counter, mapContext);
  assert candidate.Universe().Keys == setBase.Universe().Keys;
  candidate.u_volume_bound(n, n);
  assert candidate.Model() == SetCoverToCDPCSetCandidate(S.Model(), selectedQuestion.Model());

  fitness, counter := fitness_in.Insert(candidate, false, counter, fitnessContext);
  multiplicity, counter := multiplicity_in.Insert(candidate, 1, counter, multiplicityContext);
  assert S.Model() - remainingSelectedQuestions.Model() ==
    (S.Model() - remainingSelectedQuestions_in.Model()) + {selectedQuestion.Model()};
  set_population_step(S.Model(), S.Model() - remainingSelectedQuestions_in.Model(), selectedQuestion.Model(),
    baseMultiplicity, fitness_in.Model(), multiplicity_in.Model(), fitness.Model(), multiplicity.Model());
  remainingSelectedQuestions.within_bound(S, context);
  remainingSelectedQuestionsEmpty, counter := remainingSelectedQuestions.IsEmpty(counter, context);
}

// Answer-map traversal shared by element and null candidate construction.
datatype CandidateAnswerKind<T(==)> =
  | ElementAnswer(element:T)
  | NullAnswer

ghost predicate CandidateAnswerKindValid<T(!new)>(kind:CandidateAnswerKind<T>, weight:T -> nat, bits:nat)
{
  match kind
  case ElementAnswer(element) => weight(element) <= bits
  case NullAnswer => true
}

ghost function CandidateAnswerFor<T(!new)>(kind:CandidateAnswerKind<T>, question:set<T>):bool
{
  match kind
  case ElementAnswer(element) => element in question
  case NullAnswer => false
}

ghost function TargetCandidate<T(!new)>(kind:CandidateAnswerKind<T>, S:set<set<T>>):Candidate<set<T>>
{
  match kind
  case ElementAnswer(element) => SetCoverToCDPCElementCandidate(S, element)
  case NullAnswer => SetCoverToCDPCNullCandidate(S)
}

method {:isolate_assertions} BuildCandidateAnswers<T(!new)>(
    S:SetSet<T>, privateQuestion:Set<T>, kind:CandidateAnswerKind<T>,
    ghost weight:T -> nat, ghost n:nat, ghost bits:nat, ghost counter_in:nat)
    returns (candidate:Map_Set_T<T, bool>, ghost counter:nat)
  // Representation in
  requires 1 <= n && NatBits(CDPCConstructionValueBound(n)) <= bits
  requires S.Valid() && S.UCardinality() < n && S.UVolumeBound1() <= n && S.ULeafBits(weight) <= bits
  requires privateQuestion.Valid() && privateQuestion.UVolumeBound() <= n && privateQuestion.ULeafBits(weight) <= bits
  requires CandidateAnswerKindValid(kind, weight, bits)
  // State in
  requires privateQuestion.Model() == {} && {} !in S.Model()
  // Representation out
  ensures candidate.Valid()
  ensures candidate.UCardinality() <= S.Cardinality() + 1
  ensures candidate.UCardinalityKeys() <= n
  ensures candidate.ULeafBits(weight, BoolBits) <= bits
  ensures candidate.USizeBound(weight, BoolBits) <= CDPCConstructionSizeBound(n, bits) - bits
  // State out
  ensures candidate.Model() == TargetCandidate(kind, S.Model())
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + 3*BudgetCDPCConstructionPrimitive(n, bits) + n*BudgetQuestionStep(n, bits)
{
  ghost var context := SetContext(weight, CDPCConstructionSizeBound(n, bits));
  ghost var mapContext := MapContext(weight, BoolBits, CDPCConstructionSizeBound(n, bits));
  cdpc_construction_bounds(n, bits);
  S.u_volume_bound(n, n);
  candidate, counter := NewMap_Set_T(counter_in);
  var remainingQuestions:SetSet<T> := S;
  var remainingQuestionsEmpty:bool;
  remainingQuestionsEmpty, counter := remainingQuestions.IsEmpty(counter, context);
  assert counter <= counter_in + 2*BudgetCDPCConstructionPrimitive(n, bits);
  ghost var questionStart := counter;
  linear_loop_budget_zero(questionStart, BudgetQuestionStep(n, bits));
  while !remainingQuestionsEmpty
    // Progress
    decreases remainingQuestions.Cardinality()
    invariant remainingQuestionsEmpty == (remainingQuestions.Model() == {})
    // Representation
    invariant remainingQuestions.Within(S)
    invariant candidate.Valid()
    invariant candidate.UCardinality() + remainingQuestions.Cardinality() <= S.Cardinality()
    invariant candidate.UCardinalityKeys() <= n
    invariant candidate.ULeafBits(weight, BoolBits) <= bits
    // State
    invariant candidate.Model().Keys == S.Model() - remainingQuestions.Model()
    invariant forall q | q in candidate.Model() :: candidate.Model()[q] == CandidateAnswerFor(kind, q)
    // Cost
    invariant counter_in < counter
    invariant counter <= LinearLoopBudget(questionStart, BudgetQuestionStep(n, bits),
      S.Cardinality() - remainingQuestions.Cardinality())
  {
    linear_loop_budget_step(questionStart, BudgetQuestionStep(n, bits), S.Cardinality() - remainingQuestions.Cardinality());
    remainingQuestions, candidate, remainingQuestionsEmpty, counter :=
      BuildCandidateAnswerStep(S, remainingQuestions, candidate, kind, weight, n, bits, counter);
  }
  linear_loop_budget_bound(questionStart, BudgetQuestionStep(n, bits), S.Cardinality(), n);
  assert counter <= counter_in + 2*BudgetCDPCConstructionPrimitive(n, bits) + n*BudgetQuestionStep(n, bits);
  difference_empty_set(S.Model(), remainingQuestions.Model());
  candidate.u_volume_bound(n, n);
  candidate, counter := candidate.Insert(privateQuestion, false, counter, mapContext);
  candidate.u_volume_bound(n, n);
  assert candidate.Model() == TargetCandidate(kind, S.Model());
}

method {:isolate_assertions} BuildCandidateAnswerStep<T(!new)>(
    S:SetSet<T>,
    remainingQuestions_in:SetSet<T>,
    candidate_in:Map_Set_T<T, bool>,
    kind:CandidateAnswerKind<T>,
    ghost weight:T -> nat, ghost n:nat, ghost bits:nat, ghost counter_in:nat)
    returns (remainingQuestions:SetSet<T>,
             candidate:Map_Set_T<T, bool>,
             remainingQuestionsEmpty:bool,
             ghost counter:nat)
  // Progress in
  requires remainingQuestions_in.Model() != {}
  // Representation in
  requires 1 <= n && NatBits(CDPCConstructionValueBound(n)) <= bits
  requires S.Valid() && S.UCardinality() < n && S.UVolumeBound1() <= n && S.ULeafBits(weight) <= bits
  requires remainingQuestions_in.Within(S)
  requires candidate_in.Valid()
  requires candidate_in.UCardinality() < n && candidate_in.UCardinalityKeys() <= n
  requires candidate_in.ULeafBits(weight, BoolBits) <= bits
  requires CandidateAnswerKindValid(kind, weight, bits)
  // State in
  requires candidate_in.Model().Keys == S.Model() - remainingQuestions_in.Model()
  requires forall q | q in candidate_in.Model() :: candidate_in.Model()[q] == CandidateAnswerFor(kind, q)
  // Progress out
  ensures remainingQuestionsEmpty == (remainingQuestions.Model() == {})
  ensures remainingQuestions.Cardinality() == remainingQuestions_in.Cardinality() - 1
  // Representation out
  ensures remainingQuestions.Within(S)
  ensures candidate.Valid()
  ensures candidate.UCardinality() <= candidate_in.UCardinality() + 1
  ensures candidate.UCardinalityKeys() <= n
  ensures candidate.ULeafBits(weight, BoolBits) <= bits
  // State out
  ensures candidate.Model().Keys == S.Model() - remainingQuestions.Model()
  ensures forall q | q in candidate.Model() :: candidate.Model()[q] == CandidateAnswerFor(kind, q)
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetQuestionStep(n, bits)
{
  ghost var context := SetContext(weight, CDPCConstructionSizeBound(n, bits));
  ghost var mapContext := MapContext(weight, BoolBits, CDPCConstructionSizeBound(n, bits));
  cdpc_construction_bounds(n, bits);
  S.u_volume_bound(n, n);
  remainingQuestions_in.within_bound(S, context);
  candidate_in.u_volume_bound(n, n);

  var question:Set<T>;
  question, counter := remainingQuestions_in.Pick(counter_in, context);
  assert counter <= counter_in + BudgetCDPCConstructionPrimitive(n, bits);
  var answer:bool;
  match kind {
    case ElementAnswer(element) =>
      answer, counter := question.Contains(element, counter, context);
    case NullAnswer =>
      answer := false;
  }
  assert counter <= counter_in + 2*BudgetCDPCConstructionPrimitive(n, bits);
  candidate, counter := candidate_in.Insert(question, answer, counter, mapContext);
  assert counter <= counter_in + 3*BudgetCDPCConstructionPrimitive(n, bits);
  remainingQuestions, counter := remainingQuestions_in.Remove(question, counter, context);
  assert counter <= counter_in + 4*BudgetCDPCConstructionPrimitive(n, bits);
  remainingQuestions.within_bound(S, context);
  remainingQuestionsEmpty, counter := remainingQuestions.IsEmpty(counter, context);
}

// Exact thresholds on the nontrivial branch (k < sourceSetCount).
method ComputeThresholds(
    universeCardinality:nat, sourceSetCount:nat, k:nat, omega:nat, square:nat, ghost n:nat, ghost counter_in:nat)
    returns (privateLower:Rational, fitnessUpper:Rational, ghost counter:nat)
  requires 0 < universeCardinality <= n && k < sourceSetCount <= n
  requires 0 < omega <= 2*n*n && square == omega*omega
  ensures privateLower.numerator == sourceSetCount-k
  ensures privateLower.denominator == universeCardinality*omega+square+sourceSetCount-k
  ensures fitnessUpper.numerator == square && fitnessUpper.denominator == square+sourceSetCount
  ensures privateLower.Model() == SetCoverToCDPCPrivateLower(universeCardinality, sourceSetCount, k, omega)
  ensures fitnessUpper.Model() == SetCoverToCDPCFitnessUpper(sourceSetCount, omega)
  ensures privateLower.numerator <= CDPCConstructionValueBound(n)
  ensures privateLower.denominator <= CDPCConstructionValueBound(n)
  ensures fitnessUpper.numerator <= CDPCConstructionValueBound(n)
  ensures fitnessUpper.denominator <= CDPCConstructionValueBound(n)
  ensures counter_in < counter
  ensures counter <= counter_in+6*BudgetNatArithmetic(CDPCConstructionValueBound(n))
{
  ghost var maximum := CDPCConstructionValueBound(n);
  nonnegative_product_monotonic(universeCardinality, omega, n, 2*n*n);
  nonnegative_product_monotonic(omega, omega, 2*n*n, 2*n*n);
  assert 1 <= n;
  assert omega <= maximum && square <= maximum;
  var weighted, total, privateNumerator, privateDenominator, fitnessDenominator:nat;
  weighted, counter := MultiplyNat(universeCardinality, omega, counter_in);
  total, counter := AddNat(weighted, square, counter);
  total, counter := AddNat(total, sourceSetCount, counter);
  privateNumerator, counter := SubtractNat(sourceSetCount, k, counter);
  privateDenominator, counter := SubtractNat(total, k, counter);
  fitnessDenominator, counter := AddNat(square, sourceSetCount, counter);
  privateLower := Rational(privateNumerator, privateDenominator);
  fitnessUpper := Rational(square, fitnessDenominator);
  reveal SetCoverToCDPCPrivateLower(), SetCoverToCDPCFitnessUpper();
}

lemma rational_unit_models()
  ensures Rational(0, 1).Model() == 0.0 && Rational(1, 1).Model() == 1.0
{}

// Pure-model predicates and lemmas supporting exact population correspondence.
ghost function {:opaque} ElementFiber<T(!new)>(processed:set<T>, S:set<set<T>>, candidate:Candidate<set<T>>):set<T>
{
  set u | u in processed && SetCoverToCDPCElementCandidate(S, u) == candidate
}

ghost predicate {:opaque} ElementPopulationMatches<T(!new)>(
    processed:set<T>, S:set<set<T>>, omega:nat,
    fitness:map<Candidate<set<T>>, bool>, multiplicity:map<Candidate<set<T>>, nat>)
{
  fitness.Keys == SetCoverToCDPCElementTypes(processed, S) &&
  multiplicity.Keys == SetCoverToCDPCElementTypes(processed, S) &&
  (forall c | c in fitness :: !fitness[c]) &&
  (forall c | c in multiplicity :: multiplicity[c] == omega * |ElementFiber(processed, S, c)|) &&
  (forall c | c in multiplicity :: multiplicity[c] <= |processed| * omega)
}

ghost predicate {:opaque} SetPopulationMatches<T(!new)>(
    S:set<set<T>>, processedSets:set<set<T>>,
    baseMultiplicity:map<Candidate<set<T>>, nat>,
    fitness:map<Candidate<set<T>>, bool>, multiplicity:map<Candidate<set<T>>, nat>)
  requires {} !in S && processedSets <= S
{
  (forall c | c in baseMultiplicity :: {} in c && !c[{}]) &&
  fitness.Keys == baseMultiplicity.Keys + SetCoverToCDPCSetTypes(S, processedSets) &&
  multiplicity.Keys == baseMultiplicity.Keys + SetCoverToCDPCSetTypes(S, processedSets) &&
  (forall c | c in fitness :: !fitness[c]) &&
  (forall c | c in baseMultiplicity :: multiplicity[c] == baseMultiplicity[c]) &&
  (forall c | c in SetCoverToCDPCSetTypes(S, processedSets) :: multiplicity[c] == 1)
}

lemma element_population_empty<T(!new)>(S:set<set<T>>, omega:nat)
  ensures ElementPopulationMatches({}, S, omega, map[], map[])
{
  reveal ElementPopulationMatches();
}

lemma element_population_bound<T(!new)>(
    processed:set<T>, S:set<set<T>>, omega:nat,
    fitness:map<Candidate<set<T>>, bool>, multiplicity:map<Candidate<set<T>>, nat>)
  requires ElementPopulationMatches(processed, S, omega, fitness, multiplicity)
  ensures forall c | c in multiplicity :: multiplicity[c] <= |processed| * omega
{
  reveal ElementPopulationMatches();
}

lemma element_population_step<T(!new)>(
    processed:set<T>, S:set<set<T>>, element:T, omega:nat, newCount:nat,
    fitness_in:map<Candidate<set<T>>, bool>, multiplicity_in:map<Candidate<set<T>>, nat>,
    fitness:map<Candidate<set<T>>, bool>, multiplicity:map<Candidate<set<T>>, nat>)
  requires element !in processed
  requires ElementPopulationMatches(processed, S, omega, fitness_in, multiplicity_in)
  requires var cand := SetCoverToCDPCElementCandidate(S, element);
    newCount == (if cand in multiplicity_in then multiplicity_in[cand] + omega else omega) &&
    fitness == fitness_in[cand := false] &&
    multiplicity == multiplicity_in[cand := newCount]
  ensures ElementPopulationMatches(processed + {element}, S, omega, fitness, multiplicity)
{
  reveal ElementPopulationMatches(), ElementFiber();
  var processed' := processed + {element};
  var cand := SetCoverToCDPCElementCandidate(S, element);
  assert fitness.Keys == SetCoverToCDPCElementTypes(processed', S);
  assert multiplicity.Keys == SetCoverToCDPCElementTypes(processed', S);
  forall c | c in multiplicity
    ensures multiplicity[c] == omega * |ElementFiber(processed', S, c)|
    ensures multiplicity[c] <= |processed'| * omega
  {
    if c == cand {
      assert ElementFiber(processed', S, cand) == ElementFiber(processed, S, cand) + {element};
      assert element !in ElementFiber(processed, S, cand);
      if cand in multiplicity_in {
        multiplication_distributive(omega, |ElementFiber(processed, S, cand)|, 1);
      } else {
        assert ElementFiber(processed, S, cand) == {} by {
          if ElementFiber(processed, S, cand) != {} {
            var u :| u in ElementFiber(processed, S, cand);
            assert cand in SetCoverToCDPCElementTypes(processed, S);
          }
        }
      }
    } else {
      assert ElementFiber(processed', S, c) == ElementFiber(processed, S, c);
    }
    subset_cardinality_bound_set(ElementFiber(processed', S, c), processed');
    nonnegative_product_monotonic(|ElementFiber(processed', S, c)|, omega, |processed'|, omega);
  }
}

lemma set_population_empty<T(!new)>(
    U:set<T>, S:set<set<T>>, omega:nat,
    fitness:map<Candidate<set<T>>, bool>, multiplicity:map<Candidate<set<T>>, nat>)
  requires {} !in S
  requires ElementPopulationMatches(U, S, omega, fitness, multiplicity)
  ensures SetPopulationMatches(S, {}, multiplicity, fitness, multiplicity)
{
  reveal ElementPopulationMatches(), SetPopulationMatches();
  forall c | c in multiplicity
    ensures {} in c && !c[{}]
  {
    var u :| u in U && SetCoverToCDPCElementCandidate(S, u) == c;
  }
}

lemma set_population_step<T(!new)>(
    S:set<set<T>>, processedSets:set<set<T>>, selected:set<T>,
    baseMultiplicity:map<Candidate<set<T>>, nat>,
    fitness_in:map<Candidate<set<T>>, bool>, multiplicity_in:map<Candidate<set<T>>, nat>,
    fitness:map<Candidate<set<T>>, bool>, multiplicity:map<Candidate<set<T>>, nat>)
  requires {} !in S && processedSets <= S && selected in S - processedSets
  requires SetPopulationMatches(S, processedSets, baseMultiplicity, fitness_in, multiplicity_in)
  requires var cand := SetCoverToCDPCSetCandidate(S, selected);
    fitness == fitness_in[cand := false] && multiplicity == multiplicity_in[cand := 1]
  ensures SetPopulationMatches(S, processedSets + {selected}, baseMultiplicity, fitness, multiplicity)
{
  reveal SetPopulationMatches();
  var cand := SetCoverToCDPCSetCandidate(S, selected);
  assert cand !in baseMultiplicity by { assert cand[{}]; }
  assert SetCoverToCDPCSetTypes(S, processedSets + {selected}) ==
    SetCoverToCDPCSetTypes(S, processedSets) + {cand};
}

lemma {:isolate_assertions} cdpc_nontrivial_model_equality<T(!new)>(
    U:set<T>, S:set<set<T>>, k:nat, omega:nat,
    elementFitness:map<Candidate<set<T>>, bool>,
    elementMultiplicity:map<Candidate<set<T>>, nat>,
    preNullFitness:map<Candidate<set<T>>, bool>,
    preNullMultiplicity:map<Candidate<set<T>>, nat>,
    r:CDPCModel<set<T>>)
  requires SetCoverValidInstance(SetSystemModel(U, S, k))
  requires {} !in S && k < |S|
  requires omega == 2 * |U| * |S| && 0 < omega
  requires ElementPopulationMatches(U, S, omega, elementFitness, elementMultiplicity)
  requires SetPopulationMatches(S, S, elementMultiplicity, preNullFitness, preNullMultiplicity)
  requires r.questions == S + {{}} && r.privateQuestions == {{}}
  requires r.fitness == preNullFitness[SetCoverToCDPCNullCandidate(S) := true]
  requires r.multiplicity == preNullMultiplicity[SetCoverToCDPCNullCandidate(S) := omega * omega]
  requires r.thresholds == CDPCThresholds(
    SetCoverToCDPCPrivateLower(|U|, |S|, k, omega), 1.0, 0.0, SetCoverToCDPCFitnessUpper(|S|, omega))
  ensures r == SetCoverToCDPCNontrivial(SetSystemModel(U, S, k))
{
  reveal ElementPopulationMatches(), SetPopulationMatches(), SetCoverToCDPCNontrivial();
  var target := SetCoverToCDPCNontrivial(SetSystemModel(U, S, k));
  var elementTypes := SetCoverToCDPCElementTypes(U, S);
  var setTypes := SetCoverToCDPCSetTypes(S, S);
  var nullCand := SetCoverToCDPCNullCandidate(S);
  assert r.fitness.Keys == target.fitness.Keys;
  assert r.multiplicity.Keys == target.multiplicity.Keys;
  forall c | c in r.fitness
    ensures r.fitness[c] == target.fitness[c]
    ensures r.multiplicity[c] == target.multiplicity[c]
  {
    reveal SetCoverToCDPCCandidateMultiplicity(), ElementFiber();
    if c == nullCand {
      assert r.fitness[c] && target.fitness[c];
      assert r.multiplicity[c] == omega * omega == target.multiplicity[c];
    } else if c in elementTypes {
      var u :| u in U && SetCoverToCDPCElementCandidate(S, u) == c;
      assert u in ElementFiber(U, S, c);
      assert ElementFiber(U, S, c) != {};
      assert ElementFiber(U, S, c) == (set x | x in U && SetCoverToCDPCElementCandidate(S, x) == c);
      assert r.multiplicity[c] == preNullMultiplicity[c] == elementMultiplicity[c];
    } else {
      assert c in setTypes;
      var s :| s in S && SetCoverToCDPCSetCandidate(S, s) == c;
      assert c[{}];
      assert (set x | x in U && SetCoverToCDPCElementCandidate(S, x) == c) == {} by {
        forall x | x in U
          ensures SetCoverToCDPCElementCandidate(S, x) != c
        { assert !SetCoverToCDPCElementCandidate(S, x)[{}]; }
      }
      assert r.multiplicity[c] == preNullMultiplicity[c] == 1 == target.multiplicity[c];
    }
  }
  assert r.fitness == target.fitness;
  assert r.multiplicity == target.multiplicity;
}
