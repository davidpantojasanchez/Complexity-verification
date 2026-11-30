include "../Budgets/CDPCBudgets.dfy"
include "../Problems/CDPCRepresentation.dfy"
include "../Foundations/ExactCollectionSizes.dfy"
include "../Foundations/CollectionLaws.dfy"
include "../Foundations/LoopCosts.dfy"
include "../Problems/CDPCLemmas.dfy"
include "../Collections/Set.dfy"
include "../Collections/Map.dfy"
include "../Arithmetic/CostedArithmetic.dfy"

// Classification and privacy checks

method CheckClassification<Q(!new)>(
    candidates:Map_Map_T<Q, bool, bool>,
    fitness:Map_Map_T<Q, bool, bool>,
    multiplicity:Map_Map_T<Q, bool, nat>,
    fitnessLower:Rational,
    fitnessUpper:Rational,
    ghost maximum:nat, ghost n:nat, ghost weight:Q -> nat,
    ghost counter_in:nat)
    returns (accepted:bool, ghost counter:nat)
  // Representation in
  requires candidates.Keys() != {}
  requires candidates.Valid()
  requires fitness.Valid()
  requires multiplicity.Valid()
  requires candidates.Keys() <= fitness.Keys()
  requires candidates.Keys() <= multiplicity.Keys()
  // State in
  requires fitness.SizeBound(weight, BoolBits, BoolBits) <= n
  requires candidates.SizeBound(weight, BoolBits, BoolBits) <= n
  requires multiplicity.SizeBound(weight, BoolBits, NatBits) <= n
  requires NatBits(maximum) <= n
  requires forall candidate | candidate in candidates.Keys() :: multiplicity.Model()[candidate] <= maximum
  requires RationalBits(fitnessLower) <= n && RationalBits(fitnessUpper) <= n
  // State out
  ensures accepted == ClassificationDecided(
    candidates.Keys(), fitness.Model(), multiplicity.Model(),
    fitnessLower.Model(), fitnessUpper.Model())
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetCDPCClassification(n)
{
  var totalSum:nat;
  totalSum, counter := ComputeMultiplicitySum(
    candidates, multiplicity, maximum, n, weight, counter_in);
  var fitSum:nat;
  fitSum, counter := ComputeFitSum(
    candidates, fitness, multiplicity, maximum, n, weight, counter);
  var below, above, unused:bool;
  below, unused, counter := CompareCDPCThreshold(fitSum, totalSum, fitnessLower, n, counter);
  unused, above, counter := CompareCDPCThreshold(fitSum, totalSum, fitnessUpper, n, counter);
  accepted := below || above;

  assert accepted == ClassificationDecided(candidates.Keys(), fitness.Model(), multiplicity.Model(),
    fitnessLower.Model(), fitnessUpper.Model()) by {
    classification_from_sums(candidates.Keys(), fitness.Model(), multiplicity.Model(),
      totalSum, fitSum, fitnessLower.Model(), fitnessUpper.Model());
  }
}

method {:isolate_assertions} CheckPrivateSafe<Q(!new)>(
    candidates:Map_Map_T<Q, bool, bool>,
    privateQuestions:Set<Q>,
    multiplicity:Map_Map_T<Q, bool, nat>,
    privateLower:Rational,
    privateUpper:Rational,
    ghost maximum:nat, ghost n:nat, ghost weight:Q -> nat,
    ghost counter_in:nat)
    returns (accepted:bool, ghost counter:nat)
  // Progress in
  requires candidates.Keys() != {}
  // Representation in
  requires candidates.Valid()
  requires multiplicity.Valid()
  requires candidates.Keys() <= multiplicity.Keys()
  requires privateQuestions.DefaultUniverse()
  // State in
  requires privateQuestions.SizeBound(weight) <= n
  requires candidates.SizeBound(weight, BoolBits, BoolBits) <= n
  requires multiplicity.SizeBound(weight, BoolBits, NatBits) <= n
  requires NatBits(maximum) <= n
  requires forall candidate | candidate in candidates.Keys() :: multiplicity.Model()[candidate] <= maximum
  requires RationalBits(privateLower) <= n && RationalBits(privateUpper) <= n
  // State out
  ensures accepted == PrivateSafe(
    candidates.Keys(), multiplicity.Model(), privateQuestions.Model(),
    privateLower.Model(), privateUpper.Model())
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetCDPCPrivacy(n)
{
  ghost var context := SetContext(weight, n);
  var totalSum:nat;
  totalSum, counter := ComputeMultiplicitySum(
    candidates, multiplicity, maximum, n, weight, counter_in);
  var remaining:Set<Q>;
  remaining := privateQuestions;
  var empty:bool;
  empty, counter := remaining.IsEmpty(counter, context);
  accepted := true;

  ghost var baseBudget := BudgetCDPCSum(n) + BudgetOperation(n);
  ghost var stepBudget := BudgetCDPCPrivateQuestion(n) + 3*BudgetOperation(n);
  assert counter <= counter_in + baseBudget;
  linear_loop_budget_zero(baseBudget, stepBudget);
  while !empty
    // Progress
    decreases remaining.Cardinality()
    invariant empty == (remaining.Model() == {})
    // Representation
    invariant remaining.Within(privateQuestions)
    // State
    invariant accepted ==
      (forall question | question in
        privateQuestions.Model() - remaining.Model() ::
        exists privateSum:nat |
            PrivateSum(
            candidates.Keys(), question, multiplicity.Model(), privateSum) ::
          privateLower.Model() * (totalSum as real) <= (privateSum as real) <=
            privateUpper.Model() * (totalSum as real))
    // Cost
    invariant counter_in < counter
    invariant counter <= counter_in + LinearLoopBudget(
      baseBudget, stepBudget,
      privateQuestions.Cardinality() - remaining.Cardinality())
  {
    remaining.within_bound(privateQuestions, context);
    ghost var iterationCounter := counter;
    ghost var previousRemaining := remaining;
    var question:Q;
    question, counter := remaining.Pick(counter, context);
    var questionAccepted:bool;
    questionAccepted, counter := CheckPrivateQuestion(
      candidates, question, multiplicity, totalSum,
      privateLower, privateUpper, maximum, n, weight, counter);
    accepted := accepted && questionAccepted;
    remaining, counter := remaining.Remove(question, counter, context);
    empty, counter := remaining.IsEmpty(counter, context);

    assert counter <= iterationCounter + stepBudget;
    linear_loop_budget_step(baseBudget, stepBudget, privateQuestions.Cardinality() - previousRemaining.Cardinality());

    assert privateQuestions.Model() - remaining.Model() ==
      (privateQuestions.Model() - previousRemaining.Model()) + {question};
  }
  difference_empty_set(privateQuestions.Model(), remaining.Model());
  private_safe_from_total(
    candidates.Keys(), multiplicity.Model(), privateQuestions.Model(),
    totalSum, privateLower.Model(), privateUpper.Model());
  linear_loop_budget_bound(
    baseBudget, stepBudget,
    privateQuestions.Cardinality(), n);
}

method CheckPrivateQuestion<Q(!new)>(
    candidates:Map_Map_T<Q, bool, bool>,
    question:Q,
    multiplicity:Map_Map_T<Q, bool, nat>,
    totalSum:nat,
    privateLower:Rational,
    privateUpper:Rational,
    ghost maximum:nat, ghost n:nat, ghost weight:Q -> nat,
    ghost counter_in:nat)
    returns (accepted:bool, ghost counter:nat)
  // Representation in
  requires candidates.Valid()
  requires multiplicity.Valid()
  requires candidates.Keys() <= multiplicity.Keys()
  requires MultiplicitySum(
    candidates.Keys(), multiplicity.Model(), totalSum)
  // State in
  requires weight(question) <= n
  requires candidates.SizeBound(weight, BoolBits, BoolBits) <= n
  requires multiplicity.SizeBound(weight, BoolBits, NatBits) <= n
  requires NatBits(maximum) <= n
  requires forall candidate | candidate in candidates.Keys() :: multiplicity.Model()[candidate] <= maximum
  requires RationalBits(privateLower) <= n && RationalBits(privateUpper) <= n
  requires NatBits(totalSum) <= 2*n+1
  // State out
  ensures accepted ==
    (exists privateSum:nat |
      PrivateSum(
        candidates.Keys(), question, multiplicity.Model(), privateSum) ::
      privateLower.Model() * (totalSum as real) <= (privateSum as real) <=
        privateUpper.Model() * (totalSum as real))
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetCDPCPrivateQuestion(n)
{
  var privateSum:nat;
  privateSum, counter := ComputePrivateSum(
    candidates, question, multiplicity, maximum, n, weight, counter_in);
  var aboveLower, belowUpper, unused:bool;
  unused, aboveLower, counter := CompareCDPCThreshold(privateSum, totalSum, privateLower, n, counter);
  belowUpper, unused, counter := CompareCDPCThreshold(privateSum, totalSum, privateUpper, n, counter);
  accepted := aboveLower && belowUpper;
  assert accepted == (privateLower.Model() * (totalSum as real) <= (privateSum as real) <=
    privateUpper.Model() * (totalSum as real));

  private_question_from_sum(
    candidates.Keys(), question, multiplicity.Model(),
    totalSum, privateSum, privateLower.Model(), privateUpper.Model());

}

// Population filtering and multiplicity-based sums

method {:isolate_assertions} FilterCandidateMap<Q(!new)>(
    candidates:Map_Map_T<Q, bool, bool>,
    question:Q,
    answer:bool,
    ghost n:nat, ghost weight:Q -> nat, ghost counter_in:nat)
    returns (filtered:Map_Map_T<Q, bool, bool>, ghost counter:nat)
  // Representation in
  requires candidates.Valid()
  requires candidates.SizeBound(weight, BoolBits, BoolBits) <= n
  requires weight(question) <= n
  // Representation out
  ensures filtered.Valid()
  ensures filtered.Within(candidates)
  // State out
  ensures filtered.Keys() ==
    FilterCandidates(candidates.Keys(), question, answer)
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in +
    BudgetCDPCFilter(n)
{
  ghost var context := NestedMapContext(weight, BoolBits, BoolBits, n);
  var remaining:Map_Map_T<Q, bool, bool> := candidates;
  filtered := candidates;
  var empty:bool;
  empty, counter := remaining.IsEmpty(counter_in, context);
  ghost var baseBudget := BudgetOperation(n);
  ghost var stepBudget := 6*BudgetOperation(n);
  assert counter <= counter_in + baseBudget;
  linear_loop_budget_zero(baseBudget, stepBudget);
  while !empty
    // Progress
    decreases remaining.Cardinality()
    invariant empty == (remaining.Model() == map[])
    // Representation
    invariant remaining.Within(candidates)
    invariant filtered.Within(candidates)
    // State
    invariant filtered.Keys() ==
      FilterCandidates(candidates.Keys() - remaining.Keys(), question, answer) +
      remaining.Keys()
    // Cost
    invariant counter_in < counter
    invariant counter <= counter_in + LinearLoopBudget(
      baseBudget, stepBudget, candidates.Cardinality() - remaining.Cardinality())
  {
    linear_loop_budget_step(baseBudget, stepBudget, candidates.Cardinality() - remaining.Cardinality());
    remaining, filtered, empty, counter :=
      FilterCandidateMapStep(candidates, remaining, filtered, question, answer, n, weight, counter);
  }
  assert remaining.Cardinality() == 0;
  assert counter <= counter_in + LinearLoopBudget(baseBudget, stepBudget, candidates.Cardinality());
  filtered.within_bound(candidates, context);
  linear_loop_budget_bound(
    baseBudget, stepBudget, candidates.Cardinality(), n);
}

// Filter one candidate and advance the traversal.
method {:isolate_assertions} FilterCandidateMapStep<Q(!new)>(
    candidates:Map_Map_T<Q, bool, bool>,
    remaining_in:Map_Map_T<Q, bool, bool>,
    filtered_in:Map_Map_T<Q, bool, bool>,
    question:Q,
    answer:bool,
    ghost n:nat, ghost weight:Q -> nat, ghost counter_in:nat)
    returns (remaining:Map_Map_T<Q, bool, bool>,
             filtered:Map_Map_T<Q, bool, bool>,
             empty:bool, ghost counter:nat)
  // Progress in
  requires remaining_in.Model() != map[]
  requires candidates.SizeBound(weight, BoolBits, BoolBits) <= n
  requires weight(question) <= n
  // Representation in
  requires remaining_in.Within(candidates)
  requires filtered_in.Within(candidates)
  // State in
  requires filtered_in.Keys() ==
    FilterCandidates(candidates.Keys() - remaining_in.Keys(), question, answer) +
    remaining_in.Keys()
  // Progress out
  ensures remaining.Cardinality() == remaining_in.Cardinality() - 1
  ensures empty == (remaining.Model() == map[])
  // Representation out
  ensures remaining.Within(candidates)
  ensures filtered.Within(candidates)
  // State out
  ensures filtered.Keys() ==
    FilterCandidates(candidates.Keys() - remaining.Keys(), question, answer) +
    remaining.Keys()
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + 6*BudgetOperation(n)
{
  ghost var context := NestedMapContext(weight, BoolBits, BoolBits, n);
  ghost var keyContext := NestedMapKeyContext(context);
  remaining_in.within_bound(candidates, context);
  filtered_in.within_bound(candidates, context);
  remaining := remaining_in;
  filtered := filtered_in;
  var candidate:Map<Q, bool>;
  candidate, counter := remaining.PickKey(counter_in, context);
  remaining, counter := remaining.Remove(candidate, counter, context);

  var keep:bool;
  keep, counter := candidate.ContainsKey(question, counter, keyContext);
  if keep {
    var candidateAnswer:bool;
    candidateAnswer, counter := candidate.Get(question, counter, keyContext);
    keep := candidateAnswer == answer;
  }
  if !keep {
    filtered, counter := filtered.Remove(candidate, counter, context);
  }
  empty, counter := remaining.IsEmpty(counter, context);
  assert candidates.Keys() - remaining.Keys() ==
    (candidates.Keys() - remaining_in.Keys()) + {candidate.Model()};
  assert FilterCandidates(
    candidates.Keys() - remaining.Keys(), question, answer) ==
    if keep then
      FilterCandidates(
        candidates.Keys() - remaining_in.Keys(), question, answer) +
      {candidate.Model()}
    else
      FilterCandidates(
        candidates.Keys() - remaining_in.Keys(), question, answer);
}

// One accumulator covers map operations and length-sensitive additions.
method ComputeMultiplicitySum<Q(!new)>(
    candidates:Map_Map_T<Q, bool, bool>,
    multiplicity:Map_Map_T<Q, bool, nat>,
    ghost maximum:nat, ghost n:nat, ghost weight:Q -> nat,
    ghost counter_in:nat)
    returns (sum:nat, ghost counter:nat)
  // Representation in
  requires candidates.Valid()
  requires multiplicity.Valid()
  requires candidates.Keys() <= multiplicity.Keys()
  // State in
  requires candidates.SizeBound(weight, BoolBits, BoolBits) <= n
  requires multiplicity.SizeBound(weight, BoolBits, NatBits) <= n
  requires NatBits(maximum) <= n
  requires forall candidate | candidate in candidates.Keys() ::
    multiplicity.Model()[candidate] <= maximum
  // State out
  ensures MultiplicitySum(candidates.Keys(), multiplicity.Model(), sum)
  ensures sum <= candidates.Cardinality() * maximum
  ensures NatBits(sum) <= NatBits(candidates.Cardinality()) + NatBits(maximum)
  ensures NatBits(sum) <= 2*n+1
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetCDPCSum(n)
{
  ghost var context := NestedMapContext(weight, BoolBits, BoolBits, n);
  ghost var primitiveBudget := BudgetOperation(n);
  nat_bits_linear_bound(candidates.Cardinality());
  var remaining:Map_Map_T<Q, bool, bool> := candidates;
  var empty:bool;
  empty, counter := remaining.IsEmpty(counter_in, context);
  sum := 0;
  ghost var populationBits := NatBits(candidates.Cardinality()) + NatBits(maximum);
  nat_multiplication_monotonic(candidates.Cardinality(), 0, maximum);
  cdpc_sum_bits_from_count(0, candidates.Cardinality(), maximum);
  linear_loop_budget_zero(0, maximum);
  multiplicity_sum_empty(multiplicity.Model());
  ghost var baseBudget := primitiveBudget;
  ghost var stepBudget := 7*primitiveBudget;
  linear_loop_budget_zero(baseBudget, stepBudget);
  assert candidates.Keys() - remaining.Keys() == {};

  ghost var processed:nat := 0;
  while !empty
    // Progress
    decreases remaining.Cardinality()
    invariant empty == (remaining.Model() == map[])
    // Representation
    invariant remaining.Within(candidates)
    // State
    invariant processed + remaining.Cardinality() == candidates.Cardinality()
    invariant sum <= LinearLoopBudget(0, maximum, processed)
    invariant NatBits(sum) <= populationBits
    invariant MultiplicitySum(
      candidates.Keys() - remaining.Keys(), multiplicity.Model(), sum)
    // Cost
    invariant counter_in < counter
    invariant counter <= counter_in + LinearLoopBudget(baseBudget, stepBudget, processed)
  {
    linear_loop_budget_step(baseBudget, stepBudget, processed);
    remaining, sum, empty, counter := ComputeMultiplicitySumStep(
      candidates, remaining, multiplicity, sum, processed, populationBits, maximum, n, weight, counter);
    processed := processed + 1;
  }
  linear_loop_budget_bound(0, maximum, processed, candidates.Cardinality());
  linear_loop_budget_bound(baseBudget, stepBudget, processed, n);
  difference_empty_set(candidates.Keys(), remaining.Keys());
}

method ComputeMultiplicitySumStep<Q(!new)>(
    candidates:Map_Map_T<Q, bool, bool>,
    remaining_in:Map_Map_T<Q, bool, bool>,
    multiplicity:Map_Map_T<Q, bool, nat>,
    sum_in:nat,
    ghost processed:nat, ghost populationBits:nat,
    ghost maximum:nat, ghost n:nat, ghost weight:Q -> nat,
    ghost counter_in:nat)
    returns (remaining:Map_Map_T<Q, bool, bool>, sum:nat, empty:bool, ghost counter:nat)
  // Progress in
  requires remaining_in.Model() != map[]
  requires processed + remaining_in.Cardinality() == candidates.Cardinality()
  // Representation in
  requires remaining_in.Within(candidates)
  requires multiplicity.Valid()
  requires candidates.Keys() <= multiplicity.Keys()
  requires candidates.SizeBound(weight, BoolBits, BoolBits) <= n
  requires multiplicity.SizeBound(weight, BoolBits, NatBits) <= n
  requires NatBits(maximum) <= n
  requires populationBits == NatBits(candidates.Cardinality()) + NatBits(maximum)
  requires populationBits <= 2*n+1
  // State in
  requires forall candidate | candidate in candidates.Keys() :: multiplicity.Model()[candidate] <= maximum
  requires sum_in <= LinearLoopBudget(0, maximum, processed)
  requires NatBits(sum_in) <= populationBits
  requires MultiplicitySum(candidates.Keys() - remaining_in.Keys(), multiplicity.Model(), sum_in)
  // Progress out
  ensures remaining.Cardinality() == remaining_in.Cardinality() - 1
  ensures empty == (remaining.Model() == map[])
  // Representation out
  ensures remaining.Within(candidates)
  // State out
  ensures sum <= LinearLoopBudget(0, maximum, processed+1)
  ensures NatBits(sum) <= populationBits
  ensures MultiplicitySum(candidates.Keys() - remaining.Keys(), multiplicity.Model(), sum)
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + 5*BudgetOperation(n)
{
  ghost var context := NestedMapContext(weight, BoolBits, BoolBits, n);
  ghost var multiplicityContext := NestedMapContext(weight, BoolBits, NatBits, n);
  remaining_in.within_bound(candidates, context);
  var candidate:Map<Q, bool>;
  candidate, counter := remaining_in.PickKey(counter_in, context);
  var candidateMultiplicity:nat;
  candidateMultiplicity, counter := multiplicity.Get(candidate, counter, multiplicityContext);
  nat_bits_monotonic(candidateMultiplicity, maximum);
  sum, counter := AddNat(sum_in, candidateMultiplicity, counter);
  remaining, counter := remaining_in.Remove(candidate, counter, context);
  empty, counter := remaining.IsEmpty(counter, context);

  cdpc_sum_step_bound(sum, sum_in, processed, candidates.Cardinality(), maximum);
  multiplicity_sum_progress(
    candidates.Keys(), remaining_in.Keys(), remaining.Keys(),
    candidate.Model(), multiplicity.Model(), sum_in, sum);
}

method ComputeFitSum<Q(!new)>(
    candidates:Map_Map_T<Q, bool, bool>,
    fitness:Map_Map_T<Q, bool, bool>,
    multiplicity:Map_Map_T<Q, bool, nat>,
    ghost maximum:nat, ghost n:nat, ghost weight:Q -> nat,
    ghost counter_in:nat)
    returns (sum:nat, ghost counter:nat)
  // Representation in
  requires candidates.Valid()
  requires fitness.Valid()
  requires multiplicity.Valid()
  requires candidates.Keys() <= fitness.Keys()
  requires candidates.Keys() <= multiplicity.Keys()
  // State in
  requires fitness.SizeBound(weight, BoolBits, BoolBits) <= n
  requires candidates.SizeBound(weight, BoolBits, BoolBits) <= n
  requires multiplicity.SizeBound(weight, BoolBits, NatBits) <= n
  requires NatBits(maximum) <= n
  requires forall candidate | candidate in candidates.Keys() ::
    multiplicity.Model()[candidate] <= maximum
  // State out
  ensures FitSum(
    candidates.Keys(), fitness.Model(), multiplicity.Model(), sum)
  ensures sum <= candidates.Cardinality() * maximum
  ensures NatBits(sum) <= NatBits(candidates.Cardinality()) + NatBits(maximum)
  ensures NatBits(sum) <= 2*n+1
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetCDPCSum(n)
{
  ghost var context := NestedMapContext(weight, BoolBits, BoolBits, n);
  ghost var primitiveBudget := BudgetOperation(n);
  nat_bits_linear_bound(candidates.Cardinality());
  var remaining:Map_Map_T<Q, bool, bool> := candidates;
  var empty:bool;
  empty, counter := remaining.IsEmpty(counter_in, context);
  sum := 0;
  ghost var populationBits := NatBits(candidates.Cardinality()) + NatBits(maximum);
  nat_multiplication_monotonic(candidates.Cardinality(), 0, maximum);
  cdpc_sum_bits_from_count(0, candidates.Cardinality(), maximum);
  linear_loop_budget_zero(0, maximum);
  multiplicity_sum_empty(multiplicity.Model());
  ghost var baseBudget := primitiveBudget;
  ghost var stepBudget := 7*primitiveBudget;
  linear_loop_budget_zero(baseBudget, stepBudget);
  assert (set candidate | candidate in
            candidates.Keys() - remaining.Keys() &&
            candidate in fitness.Model() && fitness.Model()[candidate] :: candidate) == {};

  ghost var processed:nat := 0;
  while !empty
    // Progress
    decreases remaining.Cardinality()
    invariant empty == (remaining.Model() == map[])
    // Representation
    invariant remaining.Within(candidates)
    // State
    invariant processed + remaining.Cardinality() == candidates.Cardinality()
    invariant sum <= LinearLoopBudget(0, maximum, processed)
    invariant NatBits(sum) <= populationBits
    invariant MultiplicitySum(
      set candidate | candidate in
        candidates.Keys() - remaining.Keys() &&
        candidate in fitness.Model() && fitness.Model()[candidate] :: candidate,
      multiplicity.Model(), sum)
    // Cost
    invariant counter_in < counter
    invariant counter <= counter_in + LinearLoopBudget(baseBudget, stepBudget, processed)
  {
    linear_loop_budget_step(baseBudget, stepBudget, processed);
    remaining, sum, empty, counter := ComputeFitSumStep(
      candidates, remaining, fitness, multiplicity, sum, processed, populationBits, maximum, n, weight, counter);
    processed := processed + 1;
  }
  linear_loop_budget_bound(0, maximum, processed, candidates.Cardinality());
  linear_loop_budget_bound(baseBudget, stepBudget, processed, n);
  difference_empty_set(candidates.Keys(), remaining.Keys());
  fit_sum_definition(
    candidates.Keys(), fitness.Model(), multiplicity.Model(), sum,
    set candidate | candidate in candidates.Keys() &&
                    candidate in fitness.Model() &&
                    fitness.Model()[candidate] :: candidate);
}

method ComputeFitSumStep<Q(!new)>(
    candidates:Map_Map_T<Q, bool, bool>,
    remaining_in:Map_Map_T<Q, bool, bool>,
    fitness:Map_Map_T<Q, bool, bool>,
    multiplicity:Map_Map_T<Q, bool, nat>,
    sum_in:nat,
    ghost processed:nat, ghost populationBits:nat,
    ghost maximum:nat, ghost n:nat, ghost weight:Q -> nat,
    ghost counter_in:nat)
    returns (remaining:Map_Map_T<Q, bool, bool>, sum:nat, empty:bool, ghost counter:nat)
  // Progress in
  requires remaining_in.Model() != map[]
  requires processed + remaining_in.Cardinality() == candidates.Cardinality()
  // Representation in
  requires remaining_in.Within(candidates)
  requires fitness.Valid() && multiplicity.Valid()
  requires candidates.Keys() <= fitness.Keys()
  requires candidates.Keys() <= multiplicity.Keys()
  requires candidates.SizeBound(weight, BoolBits, BoolBits) <= n
  requires fitness.SizeBound(weight, BoolBits, BoolBits) <= n
  requires multiplicity.SizeBound(weight, BoolBits, NatBits) <= n
  requires NatBits(maximum) <= n
  requires populationBits == NatBits(candidates.Cardinality()) + NatBits(maximum)
  requires populationBits <= 2*n+1
  // State in
  requires forall candidate | candidate in candidates.Keys() :: multiplicity.Model()[candidate] <= maximum
  requires sum_in <= LinearLoopBudget(0, maximum, processed)
  requires NatBits(sum_in) <= populationBits
  requires MultiplicitySum(
    set candidate | candidate in
      candidates.Keys() - remaining_in.Keys() &&
      candidate in fitness.Model() && fitness.Model()[candidate] :: candidate,
    multiplicity.Model(), sum_in)
  // Progress out
  ensures remaining.Cardinality() == remaining_in.Cardinality() - 1
  ensures empty == (remaining.Model() == map[])
  // Representation out
  ensures remaining.Within(candidates)
  // State out
  ensures sum <= LinearLoopBudget(0, maximum, processed+1)
  ensures NatBits(sum) <= populationBits
  ensures MultiplicitySum(
    set candidate | candidate in
      candidates.Keys() - remaining.Keys() &&
      candidate in fitness.Model() && fitness.Model()[candidate] :: candidate,
    multiplicity.Model(), sum)
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + 6*BudgetOperation(n)
{
  ghost var context := NestedMapContext(weight, BoolBits, BoolBits, n);
  ghost var multiplicityContext := NestedMapContext(weight, BoolBits, NatBits, n);
  remaining_in.within_bound(candidates, context);
  var candidate:Map<Q, bool>;
  candidate, counter := remaining_in.PickKey(counter_in, context);
  var isFit:bool;
  isFit, counter := fitness.Get(candidate, counter, context);
  sum := sum_in;
  if isFit {
    var candidateMultiplicity:nat;
    candidateMultiplicity, counter := multiplicity.Get(candidate, counter, multiplicityContext);
    nat_bits_monotonic(candidateMultiplicity, maximum);
    sum, counter := AddNat(sum_in, candidateMultiplicity, counter);
  }
  remaining, counter := remaining_in.Remove(candidate, counter, context);
  empty, counter := remaining.IsEmpty(counter, context);

  cdpc_sum_step_bound(sum, sum_in, processed, candidates.Cardinality(), maximum);
  fit_sum_progress(
    candidates.Keys(), remaining_in.Keys(), remaining.Keys(),
    candidate.Model(), fitness.Model(), multiplicity.Model(),
    sum_in, sum, isFit);
}

method ComputePrivateSum<Q(!new)>(
    candidates:Map_Map_T<Q, bool, bool>,
    question:Q,
    multiplicity:Map_Map_T<Q, bool, nat>,
    ghost maximum:nat, ghost n:nat, ghost weight:Q -> nat,
    ghost counter_in:nat)
    returns (sum:nat, ghost counter:nat)
  // Representation in
  requires candidates.Valid()
  requires multiplicity.Valid()
  requires candidates.Keys() <= multiplicity.Keys()
  // State in
  requires weight(question) <= n
  requires candidates.SizeBound(weight, BoolBits, BoolBits) <= n
  requires multiplicity.SizeBound(weight, BoolBits, NatBits) <= n
  requires NatBits(maximum) <= n
  requires forall candidate | candidate in candidates.Keys() ::
    multiplicity.Model()[candidate] <= maximum
  // State out
  ensures PrivateSum(
    candidates.Keys(), question, multiplicity.Model(), sum)
  ensures sum <= candidates.Cardinality() * maximum
  ensures NatBits(sum) <= NatBits(candidates.Cardinality()) + NatBits(maximum)
  ensures NatBits(sum) <= 2*n+1
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetCDPCSum(n)
{
  ghost var context := NestedMapContext(weight, BoolBits, BoolBits, n);
  ghost var primitiveBudget := BudgetOperation(n);
  nat_bits_linear_bound(candidates.Cardinality());
  var remaining:Map_Map_T<Q, bool, bool> := candidates;
  var empty:bool;
  empty, counter := remaining.IsEmpty(counter_in, context);
  sum := 0;
  ghost var populationBits := NatBits(candidates.Cardinality()) + NatBits(maximum);
  nat_multiplication_monotonic(candidates.Cardinality(), 0, maximum);
  cdpc_sum_bits_from_count(0, candidates.Cardinality(), maximum);
  linear_loop_budget_zero(0, maximum);
  multiplicity_sum_empty(multiplicity.Model());
  ghost var baseBudget := primitiveBudget;
  ghost var stepBudget := 7*primitiveBudget;
  linear_loop_budget_zero(baseBudget, stepBudget);
  assert (set candidate | candidate in
            candidates.Keys() - remaining.Keys() &&
            question in candidate && candidate[question] :: candidate) == {};

  ghost var processed:nat := 0;
  while !empty
    // Progress
    decreases remaining.Cardinality()
    invariant empty == (remaining.Model() == map[])
    // Representation
    invariant remaining.Within(candidates)
    // State
    invariant processed + remaining.Cardinality() == candidates.Cardinality()
    invariant sum <= LinearLoopBudget(0, maximum, processed)
    invariant NatBits(sum) <= populationBits
    invariant MultiplicitySum(
      set candidate | candidate in
        candidates.Keys() - remaining.Keys() &&
        question in candidate && candidate[question] :: candidate,
      multiplicity.Model(), sum)
    // Cost
    invariant counter_in < counter
    invariant counter <= counter_in + LinearLoopBudget(baseBudget, stepBudget, processed)
  {
    linear_loop_budget_step(baseBudget, stepBudget, processed);
    remaining, sum, empty, counter := ComputePrivateSumStep(
      candidates, remaining, question, multiplicity, sum, processed, populationBits, maximum, n, weight, counter);
    processed := processed + 1;
  }
  linear_loop_budget_bound(0, maximum, processed, candidates.Cardinality());
  linear_loop_budget_bound(baseBudget, stepBudget, processed, n);
  difference_empty_set(candidates.Keys(), remaining.Keys());
  private_sum_definition(
    candidates.Keys(), question, multiplicity.Model(), sum,
    set candidate | candidate in candidates.Keys() &&
                    question in candidate && candidate[question] :: candidate);
}

method ComputePrivateSumStep<Q(!new)>(
    candidates:Map_Map_T<Q, bool, bool>,
    remaining_in:Map_Map_T<Q, bool, bool>,
    question:Q,
    multiplicity:Map_Map_T<Q, bool, nat>,
    sum_in:nat,
    ghost processed:nat, ghost populationBits:nat,
    ghost maximum:nat, ghost n:nat, ghost weight:Q -> nat,
    ghost counter_in:nat)
    returns (remaining:Map_Map_T<Q, bool, bool>, sum:nat, empty:bool, ghost counter:nat)
  // Progress in
  requires remaining_in.Model() != map[]
  requires processed + remaining_in.Cardinality() == candidates.Cardinality()
  // Representation in
  requires remaining_in.Within(candidates)
  requires multiplicity.Valid()
  requires candidates.Keys() <= multiplicity.Keys()
  requires weight(question) <= n
  requires candidates.SizeBound(weight, BoolBits, BoolBits) <= n
  requires multiplicity.SizeBound(weight, BoolBits, NatBits) <= n
  requires NatBits(maximum) <= n
  requires populationBits == NatBits(candidates.Cardinality()) + NatBits(maximum)
  requires populationBits <= 2*n+1
  // State in
  requires forall candidate | candidate in candidates.Keys() :: multiplicity.Model()[candidate] <= maximum
  requires sum_in <= LinearLoopBudget(0, maximum, processed)
  requires NatBits(sum_in) <= populationBits
  requires MultiplicitySum(
    set candidate | candidate in
      candidates.Keys() - remaining_in.Keys() &&
      question in candidate && candidate[question] :: candidate,
    multiplicity.Model(), sum_in)
  // Progress out
  ensures remaining.Cardinality() == remaining_in.Cardinality() - 1
  ensures empty == (remaining.Model() == map[])
  // Representation out
  ensures remaining.Within(candidates)
  // State out
  ensures sum <= LinearLoopBudget(0, maximum, processed+1)
  ensures NatBits(sum) <= populationBits
  ensures MultiplicitySum(
    set candidate | candidate in
      candidates.Keys() - remaining.Keys() &&
      question in candidate && candidate[question] :: candidate,
    multiplicity.Model(), sum)
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + 7*BudgetOperation(n)
{
  ghost var context := NestedMapContext(weight, BoolBits, BoolBits, n);
  ghost var multiplicityContext := NestedMapContext(weight, BoolBits, NatBits, n);
  ghost var keyContext := NestedMapKeyContext(context);
  remaining_in.within_bound(candidates, context);
  var candidate:Map<Q, bool>;
  candidate, counter := remaining_in.PickKey(counter_in, context);
  var selected:bool;
  selected, counter := candidate.ContainsKey(question, counter, keyContext);
  if selected {
    selected, counter := candidate.Get(question, counter, keyContext);
  }
  sum := sum_in;
  if selected {
    var candidateMultiplicity:nat;
    candidateMultiplicity, counter := multiplicity.Get(candidate, counter, multiplicityContext);
    nat_bits_monotonic(candidateMultiplicity, maximum);
    sum, counter := AddNat(sum_in, candidateMultiplicity, counter);
  }
  remaining, counter := remaining_in.Remove(candidate, counter, context);
  empty, counter := remaining.IsEmpty(counter, context);

  cdpc_sum_step_bound(sum, sum_in, processed, candidates.Cardinality(), maximum);
  private_sum_progress(
    candidates.Keys(), remaining_in.Keys(), remaining.Keys(),
    candidate.Model(), question, multiplicity.Model(),
    sum_in, sum, selected);
}

method CompareCDPCThreshold(value:nat, total:nat, threshold:Rational, ghost n:nat, ghost counter_in:nat)
    returns (atMost:bool, atLeast:bool, ghost counter:nat)
  requires NatBits(value) <= 2*n+1 && NatBits(total) <= 2*n+1
  requires RationalBits(threshold) <= n
  ensures atMost == ((value as real) <= threshold.Model() * (total as real))
  ensures atLeast == (threshold.Model() * (total as real) <= (value as real))
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetCDPCComparisonArithmetic(n)
{
  atMost, atLeast, counter := CompareNatToRational(value, total, threshold, counter_in);
  cost_compare_nat_to_rational_bound(value, total, threshold, 2*n+1, n);
}

// Supporting functional lemmas

// Relational specifications can be checked using the unique computed sums.

lemma classification_from_sums<Q(!new)>(
    candidates:set<Candidate<Q>>, fitness:map<Candidate<Q>, bool>,
    multiplicity:map<Candidate<Q>, nat>, totalSum:nat, fitSum:nat,
    lower:real, upper:real)
  requires candidates != {}
  requires candidates <= fitness.Keys
  requires candidates <= multiplicity.Keys
  requires MultiplicitySum(candidates, multiplicity, totalSum)
  requires FitSum(candidates, fitness, multiplicity, fitSum)
  ensures ClassificationDecided(candidates, fitness, multiplicity, lower, upper) ==
    ((fitSum as real) <= lower * (totalSum as real) ||
     upper * (totalSum as real) <= (fitSum as real))
{
  reveal ClassificationDecided();
  if ClassificationDecided(candidates, fitness, multiplicity, lower, upper) {
    var semanticTotal:nat, semanticFit:nat :|
      MultiplicitySum(candidates, multiplicity, semanticTotal) &&
      FitSum(candidates, fitness, multiplicity, semanticFit) &&
      ((semanticFit as real) <= lower * (semanticTotal as real) ||
       upper * (semanticTotal as real) <= (semanticFit as real));
    multiplicity_sum_unique(candidates, multiplicity, totalSum, semanticTotal);
    fit_sum_unique(candidates, fitness, multiplicity, fitSum, semanticFit);
  }
}

lemma private_safe_from_total<Q(!new)>(
    candidates:set<Candidate<Q>>, multiplicity:map<Candidate<Q>, nat>,
    privateQuestions:set<Q>, totalSum:nat, lower:real, upper:real)
  requires candidates != {}
  requires candidates <= multiplicity.Keys
  requires MultiplicitySum(candidates, multiplicity, totalSum)
  ensures PrivateSafe(candidates, multiplicity, privateQuestions, lower, upper) ==
    (forall question | question in privateQuestions ::
      exists sum:nat | PrivateSum(candidates, question, multiplicity, sum) ::
        lower * (totalSum as real) <= (sum as real) <= upper * (totalSum as real))
{
  reveal PrivateSafe();
  if PrivateSafe(candidates, multiplicity, privateQuestions, lower, upper) {
    var semanticTotal:nat :| MultiplicitySum(candidates, multiplicity, semanticTotal) &&
      (forall question | question in privateQuestions ::
        exists sum:nat | PrivateSum(candidates, question, multiplicity, sum) ::
          lower * (semanticTotal as real) <= (sum as real) <= upper * (semanticTotal as real));
    multiplicity_sum_unique(candidates, multiplicity, totalSum, semanticTotal);
  }
}

lemma private_question_from_sum<Q(!new)>(
    candidates:set<Candidate<Q>>, question:Q, multiplicity:map<Candidate<Q>, nat>,
    totalSum:nat, privateSum:nat, lower:real, upper:real)
  requires candidates <= multiplicity.Keys
  requires PrivateSum(candidates, question, multiplicity, privateSum)
  ensures forall sum:nat | PrivateSum(candidates, question, multiplicity, sum) :: sum == privateSum
  ensures (exists sum:nat | PrivateSum(candidates, question, multiplicity, sum) ::
    lower * (totalSum as real) <= (sum as real) <= upper * (totalSum as real)) ==
    (lower * (totalSum as real) <= (privateSum as real) <= upper * (totalSum as real))
{
  forall sum:nat | PrivateSum(candidates, question, multiplicity, sum)
    ensures sum == privateSum
  {
    private_sum_unique(candidates, question, multiplicity, privateSum, sum);
  }
}

lemma multiplicity_sum_progress<Q(!new)>(
    allCandidates:set<Candidate<Q>>,
    previousRemaining:set<Candidate<Q>>,
    remaining:set<Candidate<Q>>,
    candidate:Candidate<Q>,
    multiplicity:map<Candidate<Q>, nat>,
    previousSum:nat,
    sum:nat)
  requires previousRemaining <= allCandidates
  requires allCandidates <= multiplicity.Keys
  requires candidate in previousRemaining
  requires remaining == previousRemaining - {candidate}
  requires MultiplicitySum(
    allCandidates - previousRemaining, multiplicity, previousSum)
  requires sum == previousSum + multiplicity[candidate]
  ensures MultiplicitySum(allCandidates - remaining, multiplicity, sum)
{
  assert candidate !in allCandidates - previousRemaining;
  multiplicity_sum_add(
    allCandidates - previousRemaining, candidate,
    multiplicity, previousSum);
  assert allCandidates - remaining ==
    (allCandidates - previousRemaining) + {candidate};
}

lemma fit_sum_progress<Q(!new)>(
    allCandidates:set<Candidate<Q>>,
    previousRemaining:set<Candidate<Q>>,
    remaining:set<Candidate<Q>>,
    candidate:Candidate<Q>,
    fitness:map<Candidate<Q>, bool>,
    multiplicity:map<Candidate<Q>, nat>,
    previousSum:nat,
    sum:nat,
    isFit:bool)
  requires previousRemaining <= allCandidates
  requires allCandidates <= fitness.Keys
  requires allCandidates <= multiplicity.Keys
  requires candidate in previousRemaining
  requires remaining == previousRemaining - {candidate}
  requires isFit == fitness[candidate]
  requires sum == if isFit
                   then previousSum + multiplicity[candidate]
                   else previousSum
  requires MultiplicitySum(
    set element | element in allCandidates - previousRemaining &&
      element in fitness && fitness[element] :: element,
    multiplicity, previousSum)
  ensures MultiplicitySum(
    set element | element in allCandidates - remaining &&
      element in fitness && fitness[element] :: element,
    multiplicity, sum)
{
  ghost var previousFit :=
    set element | element in allCandidates - previousRemaining &&
      element in fitness && fitness[element] :: element;
  ghost var currentFit :=
    set element | element in allCandidates - remaining &&
      element in fitness && fitness[element] :: element;
  if isFit {
    assert candidate !in previousFit;
    multiplicity_sum_add(previousFit, candidate, multiplicity, previousSum);
    assert currentFit == previousFit + {candidate};
  } else {
    assert currentFit == previousFit;
  }
}

lemma private_sum_progress<Q(!new)>(
    allCandidates:set<Candidate<Q>>,
    previousRemaining:set<Candidate<Q>>,
    remaining:set<Candidate<Q>>,
    candidate:Candidate<Q>,
    question:Q,
    multiplicity:map<Candidate<Q>, nat>,
    previousSum:nat,
    sum:nat,
    selected:bool)
  requires previousRemaining <= allCandidates
  requires allCandidates <= multiplicity.Keys
  requires candidate in previousRemaining
  requires remaining == previousRemaining - {candidate}
  requires selected ==
    (question in candidate && candidate[question])
  requires sum == if selected
                   then previousSum + multiplicity[candidate]
                   else previousSum
  requires MultiplicitySum(
    set element | element in allCandidates - previousRemaining &&
      question in element && element[question] :: element,
    multiplicity, previousSum)
  ensures MultiplicitySum(
    set element | element in allCandidates - remaining &&
      question in element && element[question] :: element,
    multiplicity, sum)
{
  ghost var previousPrivate :=
    set element | element in allCandidates - previousRemaining &&
      question in element && element[question] :: element;
  ghost var currentPrivate :=
    set element | element in allCandidates - remaining &&
      question in element && element[question] :: element;
  if selected {
    assert candidate !in previousPrivate;
    multiplicity_sum_add(
      previousPrivate, candidate, multiplicity, previousSum);
    assert currentPrivate == previousPrivate + {candidate};
  } else {
    assert currentPrivate == previousPrivate;
  }
}
