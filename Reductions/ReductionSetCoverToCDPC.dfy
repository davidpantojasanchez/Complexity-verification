include "../Arithmetic/Arithmetic.dfy"
include "../Arithmetic/Rational.dfy"
include "../Problems/SetCover.dfy"
include "../Problems/CDPCLemmas.dfy"

/*
Set Cover -> CDPC

TransformationSetCoverToCDPC.dfy implements SetCoverToCDPC with polynomial
counter and output-size bounds. The two directions of set_cover_to_cdpc
construct an interview from a cover and recover a cover from an accepted interview.
*/

// Reduction definition

// The questions are the sets in S. After removing the empty set from S, {} is reserved as the private question.
ghost function SetCoverToCDPC<T(!new)>(instance:SetCoverModel<T>)
    : (r:CDPCModel<set<T>>)
  requires SetCoverValidInstance(instance)
  ensures CDPCValidInstance(r)
{
  var U, S, k := instance.universe, instance.sets, instance.k;
  var nonemptySets := S - {{}};
  set_cover_without_empty(U, S, k);
  if |nonemptySets| <= k then
    SetCoverToCDPCPositiveInstance<T>()
  else
    SetCoverToCDPCNontrivial(SetSystemModel(U, nonemptySets, k))
}

ghost function SetCoverToCDPCPositiveInstance<T(!new)>()
    : (r:CDPCModel<set<T>>)
  ensures CDPCValidInstance(r)
  ensures CDPC(r)
{
  var candidate:Candidate<set<T>> := map[{} := false];
  var fitness := map[candidate := true];
  var multiplicity:map<Candidate<set<T>>, nat> := map[candidate := 1];
  sc_cdpc_positive_instance<T>();
  CDPCModel({{}}, fitness, multiplicity, {}, CDPCThresholds(0.0, 1.0, 0.0, 1.0))
}

ghost function {:opaque} {:isolate_assertions} SetCoverToCDPCNontrivial<T(!new)>(instance:SetCoverModel<T>)
    : (r:CDPCModel<set<T>>)
  requires SetCoverValidInstance(instance)
  requires {} !in instance.sets
  requires instance.k < |instance.sets|
  ensures CDPCValidInstance(r)
  ensures r.questions == instance.sets + {{}}
  ensures r.privateQuestions == {{}}
{
  var U, S, k := instance.universe, instance.sets, instance.k;
  assert IsCover(U, S);
  assert U != {} by {
    var s :| s in S;
    assert s != {} && s <= U;
  }
  var omega := 2 * |U| * |S|;
  assert omega > 0;
  var a := SetCoverToCDPCPrivateLower(|U|, |S|, k, omega);
  var y := SetCoverToCDPCFitnessUpper(|S|, omega);

  var elementCandidates := SetCoverToCDPCElementTypes(U, S);
  var setCandidates := SetCoverToCDPCSetTypes(S, S);
  var nullCandidate := SetCoverToCDPCNullCandidate(S);
  var candidates := elementCandidates + setCandidates + {nullCandidate};

  // Coverage separates element types from the null type.
  // The private question separates set types from the other two groups.
  forall u | u in U
    ensures SetCoverToCDPCElementCandidate(S, u) != nullCandidate
  {
    sc_cdpc_element_not_null(U, S, u);
  }
  assert nullCandidate !in elementCandidates;
  assert elementCandidates * setCandidates == {};
  assert nullCandidate !in setCandidates;

  var fitness := map c | c in candidates :: c == nullCandidate;
  // Several elements can generate the same answer map: preserve their total multiplicity.
  var multiplicity := map c | c in candidates :: SetCoverToCDPCCandidateMultiplicity(U, S, omega, c);

  assert fitness.Keys == multiplicity.Keys == candidates;
  assert forall c | c in candidates :: multiplicity[c] > 0;
  assert forall c | c in candidates :: c.Keys == S + {{}};
  var result := CDPCModel(S + {{}}, fitness, multiplicity, {{}}, CDPCThresholds(a, 1.0, 0.0, y));
  cdpc_valid_instance_definition(result);
  result
}

// Candidate type generators, fibers and population projections

ghost function {:opaque} SetCoverToCDPCElementCandidate<T(!new)>(S:set<set<T>>, u:T) : (c:Candidate<set<T>>)
  ensures c.Keys == S + {{}}
  ensures !c[{}]
  ensures forall s | s in S :: c[s] == (u in s)
{
  map s | s in S + {{}} :: u in s
}

ghost function {:opaque} SetCoverToCDPCSetCandidate<T(!new)>(S:set<set<T>>, selected:set<T>) : (c:Candidate<set<T>>)
  requires {} !in S
  requires selected in S
  ensures c.Keys == S + {{}}
  ensures c[{}]
  ensures forall s | s in S :: c[s] == (s == selected)
{
  map s | s in S + {{}} :: s == {} || s == selected
}

ghost function {:opaque} SetCoverToCDPCNullCandidate<T(!new)>(S:set<set<T>>) : (c:Candidate<set<T>>)
  ensures c.Keys == S + {{}}
  ensures forall s | s in c.Keys :: !c[s]
{
  map s | s in S + {{}} :: false
}

ghost function ElementFiber<T(!new)>(processed:set<T>, S:set<set<T>>, candidate:Candidate<set<T>>):set<T>
{
  set u | u in processed && SetCoverToCDPCElementCandidate(S, u) == candidate
}

// Each set type (the only types answering true to the private question) has weight 1,
// the null type has weight omega^2, and each source element contributes omega to its answer map.
ghost function {:opaque} SetCoverToCDPCCandidateMultiplicity<T(!new)>(U:set<T>, S:set<set<T>>, omega:nat, candidate:Candidate<set<T>>) : (multiplicity:nat)
  requires omega > 0
  ensures multiplicity > 0
{
  if {} in candidate && candidate[{}] then 1
  else if candidate == SetCoverToCDPCNullCandidate(S) then omega * omega
  else
    var elements := ElementFiber(U, S, candidate);
    if elements != {} then omega * |elements| else 1
}

// Original elements compatible with a sequence of false answers. Using a set
// of asked questions is sound because InterviewFits forbids repetitions.
ghost function {:opaque} SetCoverToCDPCUncovered<T(!new)>(U:set<T>, asked:set<set<T>>):(remaining:set<T>)
  ensures remaining <= U
{ set element | element in U && (forall question | question in asked :: element !in question) }

ghost function SetCoverToCDPCElementTypes<T(!new)>(U:set<T>, S:set<set<T>>):set<Candidate<set<T>>>
{ set element | element in U :: SetCoverToCDPCElementCandidate(S, element) }

ghost function SetCoverToCDPCSetTypes<T(!new)>(S:set<set<T>>, selected:set<set<T>>):set<Candidate<set<T>>>
  requires {} !in S && selected <= S
{ set question | question in selected :: SetCoverToCDPCSetCandidate(S, question) }

ghost function SetCoverToCDPCFalsePopulation<T(!new)>(U:set<T>, S:set<set<T>>, asked:set<set<T>>):set<Candidate<set<T>>>
  requires {} !in S && asked <= S
{
  SetCoverToCDPCElementTypes(SetCoverToCDPCUncovered(U, asked), S) +
  SetCoverToCDPCSetTypes(S, S - asked) + {SetCoverToCDPCNullCandidate(S)}
}

// Section 3.1 uses (s-k)/(n*omega + omega^2 + s). Here the denominator also
// subtracts k. This gives the minimum of (s-j)/(r*omega + omega^2 + s-j)
// over the independent bounds j <= k and r <= n. ComputeThresholds uses the same rational.
ghost function {:opaque} SetCoverToCDPCPrivateLower(n:nat, s:nat, k:nat, omega:nat) : (a:real)
  requires 0 < n && k < s && 0 < omega
  ensures 0.0 < a <= 1.0
{
  ((s - k) as real) / ((n * omega + omega * omega + s - k) as real)
}

ghost function {:opaque} SetCoverToCDPCFitnessUpper(s:nat, omega:nat) : (y:real)
  requires 0 < s && 0 < omega
  ensures 0.0 < y < 1.0
{
  ((omega * omega) as real) / ((omega * omega + s) as real)
}

// Ask the cover sets until the first true answer or until the cover is exhausted.
ghost function SetCoverToCDPCInterview<T(!new)>(cover:set<set<T>>, available:set<set<T>>) : (tree:InterviewModel<set<T>>)
  requires cover <= available
  requires {} !in cover
  ensures InterviewFits(tree, available)
  decreases |cover|
{
  reveal InterviewFits();
  if cover == {} then End
  else
    var question :| question in cover;
    Ask(question, End, SetCoverToCDPCInterview(cover - {question}, available - {question}))
}

// Main equivalence theorem and normalization/trivial cases

lemma set_cover_to_cdpc<T(!new)>(instance:SetCoverModel<T>)
  requires SetCoverValidInstance(instance)
  ensures SetCover(instance) <==> CDPC(SetCoverToCDPC(instance))
{
  sc_cdpc_forward(instance);
  sc_cdpc_backward(instance);
}

lemma sc_cdpc_forward<T(!new)>(instance:SetCoverModel<T>)
  requires SetCoverValidInstance(instance)
  ensures SetCover(instance) ==> CDPC(SetCoverToCDPC(instance))
{
  var U, S, k := instance.universe, instance.sets, instance.k;
  var source := S - {{}};
  set_cover_without_empty(U, S, k);
  if |source| <= k {
    sc_cdpc_trivial(U, S, k);
  } else if SetCover(instance) {
    var cover :| SetCoverCertificate(SetSystemModel(U, source, k), cover);
    sc_cdpc_cover_interview_certificate(U, source, k, cover);
  }
}

lemma sc_cdpc_backward<T(!new)>(instance:SetCoverModel<T>)
  requires SetCoverValidInstance(instance)
  ensures CDPC(SetCoverToCDPC(instance)) ==> SetCover(instance)
{
  var U, S, k := instance.universe, instance.sets, instance.k;
  var source := S - {{}};
  set_cover_without_empty(U, S, k);
  if |source| <= k {
    sc_cdpc_trivial(U, S, k);
  } else if CDPC(SetCoverToCDPC(instance)) {
    var tree :| CDPCCertificate(SetCoverToCDPC(instance), tree);
    sc_cdpc_extract_cover(U, source, k, tree);
  }
}

// Common first step for both directions of the reduction.
lemma set_cover_without_empty<T(!new)>(U:set<T>, S:set<set<T>>, k:nat)
  requires SetCoverValidInstance(SetSystemModel(U, S, k))
  ensures IsCover(U, S - {{}})
  ensures SetCover(SetSystemModel(U, S, k)) == SetCover(SetSystemModel(U, S - {{}}, k))
{
  forall u | u in U
    ensures exists s | s in S - {{}} :: u in s
  {
    var s :| s in S && u in s;
    assert s != {};
  }
  if SetCover(SetSystemModel(U, S, k)) {
    var cover :| SetCoverCertificate(SetSystemModel(U, S, k), cover);
    assert SetCoverCertificate(SetSystemModel(U, S, k), cover);
    forall u | u in U
      ensures exists s | s in cover - {{}} :: u in s
    {
      var s :| s in cover && u in s;
      assert s != {};
    }
    assert IsCover(U, cover - {{}});
    assert |cover - {{}}| <= |cover|;
    assert SetCoverCertificate(SetSystemModel(U, S - {{}}, k), cover - {{}});
  }
  if SetCover(SetSystemModel(U, S - {{}}, k)) {
    var cover :| SetCoverCertificate(SetSystemModel(U, S - {{}}, k), cover);
    assert SetCoverCertificate(SetSystemModel(U, S - {{}}, k), cover);
    assert cover <= S;
    assert SetCoverCertificate(SetSystemModel(U, S, k), cover);
  }
}

// The trivial branch also covers an empty universe and a set of empty sets.
lemma sc_cdpc_trivial<T(!new)>(U:set<T>, S:set<set<T>>, k:nat)
  requires SetCoverValidInstance(SetSystemModel(U, S, k))
  requires |S - {{}}| <= k
  ensures SetCover(SetSystemModel(U, S, k))
  ensures var r := SetCoverToCDPC(SetSystemModel(U, S, k));
    CDPC(r)
{
  set_cover_without_empty(U, S, k);
  assert SetCoverCertificate(SetSystemModel(U, S, k), S - {{}});
}

lemma sc_cdpc_positive_instance<T(!new)>()
  ensures
    var candidate:Candidate<set<T>> := map[{} := false];
    ghost var fitness := map[candidate := true];
    var multiplicity:map<Candidate<set<T>>, nat> := map[candidate := 1];
    var instance := CDPCModel({{}}, fitness, multiplicity, {}, CDPCThresholds(0.0, 1.0, 0.0, 1.0));
    CDPCValidInstance(instance) && CDPC(instance)
{
  var candidate:Candidate<set<T>> := map[{} := false];
  var fitness := map[candidate := true];
  var multiplicity:map<Candidate<set<T>>, nat> := map[candidate := 1];
  assert fitness.Keys == {candidate};
  multiplicity_sum_singleton(candidate, multiplicity);
  fit_sum_definition({candidate}, fitness, multiplicity, 1, {candidate});
  assert ClassificationDecided(fitness.Keys, fitness, multiplicity, 0.0, 1.0);
  assert PrivateSafe(fitness.Keys, multiplicity, {}, 0.0, 1.0);
  // End witnesses the existence of an accepted interview for CDPC.
  var questions:set<set<T>> := {{}};
  var thresholds := CDPCThresholds(0.0, 1.0, 0.0, 1.0);
  reveal InterviewFits(), CDPCInterviewSemantics();
  assert CDPCCertificate(CDPCModel(questions, fitness, multiplicity, {}, thresholds), End);
}

// Population decomposition, disjointness and weighted sums

lemma sc_cdpc_element_not_null<T(!new)>(U:set<T>, S:set<set<T>>, u:T)
  requires IsCover(U, S) && u in U
  ensures SetCoverToCDPCElementCandidate(S, u) != SetCoverToCDPCNullCandidate(S)
{
  var s :| s in S && u in s;
  assert SetCoverToCDPCElementCandidate(S, u)[s] && !SetCoverToCDPCNullCandidate(S)[s];
}

// Set candidates are distinct even when source sets overlap. The private answer
// separates them from every element candidate and from the null candidate.
lemma sc_cdpc_set_candidate_distinct<T(!new)>(S:set<set<T>>, first:set<T>, second:set<T>)
  requires {} !in S && first in S && second in S
  ensures (SetCoverToCDPCSetCandidate(S, first) == SetCoverToCDPCSetCandidate(S, second)) == (first == second)
{
  assert SetCoverToCDPCSetCandidate(S, first)[first];
  assert SetCoverToCDPCSetCandidate(S, second)[first] == (first == second);
}

// Identify the initial population and thresholds used by both interview proofs.
lemma {:isolate_assertions} sc_cdpc_root_population<T(!new)>(U:set<T>, S:set<set<T>>, k:nat)
  requires SetCoverFamilyValid(U, S) && {} !in S && k < |S|
  ensures 0 < |U|
  ensures var r := SetCoverToCDPCNontrivial(SetSystemModel(U, S, k));
    var omega := 2 * |U| * |S|;
    r.fitness.Keys == r.multiplicity.Keys == SetCoverToCDPCFalsePopulation(U, S, {}) &&
    r.thresholds == CDPCThresholds(SetCoverToCDPCPrivateLower(|U|, |S|, k, omega), 1.0, 0.0, SetCoverToCDPCFitnessUpper(|S|, omega)) &&
    (forall c | c in r.fitness.Keys :: r.fitness[c] == (c == SetCoverToCDPCNullCandidate(S)) &&
      r.multiplicity[c] == SetCoverToCDPCCandidateMultiplicity(U, S, omega, c))
{
  var q :| q in S;
  assert q != {} && q <= U;
  reveal SetCoverToCDPCNontrivial(), SetCoverToCDPCUncovered();
  assert SetCoverToCDPCUncovered(U, {}) == U;
}

// After a fresh set question is answered false, update the null-path population.
lemma sc_cdpc_false_population_step<T(!new)>(U:set<T>, S:set<set<T>>, asked:set<set<T>>, question:set<T>)
  requires SetCoverFamilyValid(U, S)
  requires {} !in S
  requires asked <= S
  requires question in S - asked
  ensures FilterCandidates(SetCoverToCDPCFalsePopulation(U, S, asked), question, false) ==
          SetCoverToCDPCFalsePopulation(U, S, asked + {question})
{
  reveal SetCoverToCDPCUncovered();
  var remaining := SetCoverToCDPCUncovered(U, asked);
  assert SetCoverToCDPCUncovered(U, asked + {question}) == remaining - question;
  assert FilterCandidates(SetCoverToCDPCElementTypes(remaining, S), question, false) ==
    SetCoverToCDPCElementTypes(remaining - question, S);
  assert FilterCandidates(SetCoverToCDPCSetTypes(S, S - asked), question, false) ==
    SetCoverToCDPCSetTypes(S, S - (asked + {question}));
}

// Separate the surviving population by its private bit and fitness label.
lemma sc_cdpc_false_population_partition<T(!new)>(U:set<T>, S:set<set<T>>, asked:set<set<T>>,
    fitness:map<Candidate<set<T>>, bool>)
  requires SetCoverFamilyValid(U, S) && {} !in S && asked <= S
  requires SetCoverToCDPCFalsePopulation(U, S, {}) <= fitness.Keys
  requires forall candidate | candidate in SetCoverToCDPCFalsePopulation(U, S, {}) ::
    fitness[candidate] == (candidate == SetCoverToCDPCNullCandidate(S))
  ensures SetCoverToCDPCFalsePopulation(U, S, asked) <= fitness.Keys
  ensures SetCoverToCDPCElementTypes(SetCoverToCDPCUncovered(U, asked), S) !! SetCoverToCDPCSetTypes(S, S - asked)
  ensures (SetCoverToCDPCElementTypes(SetCoverToCDPCUncovered(U, asked), S) + SetCoverToCDPCSetTypes(S, S - asked)) !! {SetCoverToCDPCNullCandidate(S)}
  ensures (set candidate | candidate in SetCoverToCDPCFalsePopulation(U, S, asked) && candidate in fitness && fitness[candidate]) == {SetCoverToCDPCNullCandidate(S)}
  ensures (set candidate | candidate in SetCoverToCDPCFalsePopulation(U, S, asked) && {} in candidate && candidate[{}]) == SetCoverToCDPCSetTypes(S, S - asked)
{
  var elements := SetCoverToCDPCElementTypes(SetCoverToCDPCUncovered(U, asked), S);
  var sets := SetCoverToCDPCSetTypes(S, S - asked);
  var nullCandidate := SetCoverToCDPCNullCandidate(S);
  var population := SetCoverToCDPCFalsePopulation(U, S, asked);
  assert SetCoverToCDPCUncovered(U, {}) == U by { reveal SetCoverToCDPCUncovered(); }
  assert population <= SetCoverToCDPCFalsePopulation(U, S, {});
  forall candidate | candidate in elements
    ensures !candidate[{}] && candidate != nullCandidate
  {
    var element :| element in SetCoverToCDPCUncovered(U, asked) && SetCoverToCDPCElementCandidate(S, element) == candidate;
    sc_cdpc_element_not_null(U, S, element);
  }
  forall candidate | candidate in sets
    ensures candidate[{}]
  {
    var question :| question in S - asked && SetCoverToCDPCSetCandidate(S, question) == candidate;
  }
}

// Identical answers keep two elements together along every false prefix.
lemma sc_cdpc_uncovered_same_answers<T(!new)>(U:set<T>, S:set<set<T>>, asked:set<set<T>>, u:T, v:T)
  requires asked <= S && u in SetCoverToCDPCUncovered(U, asked) && v in U
  requires SetCoverToCDPCElementCandidate(S, u) == SetCoverToCDPCElementCandidate(S, v)
  ensures v in SetCoverToCDPCUncovered(U, asked)
{
  reveal SetCoverToCDPCUncovered();
  forall q | q in asked ensures v !in q {
    assert SetCoverToCDPCElementCandidate(S, u)[q] == (u in q);
    assert SetCoverToCDPCElementCandidate(S, v)[q] == (v in q);
  }
}

// A subset selected by answers contains the entire fiber of each of its element types,
// so the aggregated multiplicity omega*|fiber| agrees with the number of source elements.
lemma sc_cdpc_element_sum<T(!new)>(U:set<T>, S:set<set<T>>, remaining:set<T>, omega:nat, multiplicity:map<Candidate<set<T>>, nat>)
  requires SetCoverFamilyValid(U, S) && remaining <= U && omega > 0
  requires forall u, v | u in remaining && v in U && SetCoverToCDPCElementCandidate(S, u) == SetCoverToCDPCElementCandidate(S, v) :: v in remaining
  requires SetCoverToCDPCElementTypes(U, S) <= multiplicity.Keys
  requires forall c | c in SetCoverToCDPCElementTypes(U, S) :: multiplicity[c] == SetCoverToCDPCCandidateMultiplicity(U, S, omega, c)
  ensures MultiplicitySum(SetCoverToCDPCElementTypes(remaining, S), multiplicity, omega * |remaining|)
{
  var encode := (element:T) => SetCoverToCDPCElementCandidate(S, element);
  var image := set element | element in remaining :: encode(element);
  forall candidate | candidate in image
    ensures multiplicity[candidate] == omega * |set element | element in remaining && encode(element) == candidate|
  {
    var element :| element in remaining && encode(element) == candidate;
    sc_cdpc_element_not_null(U, S, element);
    var fiber := ElementFiber(U, S, candidate);
    assert element in fiber;
    assert fiber == (set other | other in remaining && encode(other) == candidate);
    reveal SetCoverToCDPCCandidateMultiplicity();
    assert candidate in SetCoverToCDPCElementTypes(U, S);
  }
  multiplicity_sum_fibers(remaining, encode, multiplicity, omega);
  assert image == SetCoverToCDPCElementTypes(remaining, S);
}

lemma sc_cdpc_remaining_set_sum<T(!new)>(U:set<T>, S:set<set<T>>, selected:set<set<T>>,
    omega:nat, multiplicity:map<Candidate<set<T>>, nat>)
  requires {} !in S && selected <= S && omega > 0
  requires SetCoverToCDPCSetTypes(S, selected) <= multiplicity.Keys
  requires forall candidate | candidate in SetCoverToCDPCSetTypes(S, selected) ::
    multiplicity[candidate] == SetCoverToCDPCCandidateMultiplicity(U, S, omega, candidate)
  ensures |SetCoverToCDPCSetTypes(S, selected)| == |selected|
  ensures MultiplicitySum(SetCoverToCDPCSetTypes(S, selected), multiplicity, |selected|)
{
  var encode := (question:set<T>) => if question in S then SetCoverToCDPCSetCandidate(S, question) else SetCoverToCDPCNullCandidate(S);
  forall first, second | first in selected && second in selected
    ensures encode(first) == encode(second) ==> first == second
  { sc_cdpc_set_candidate_distinct(S, first, second); }
  injective_image_cardinality_set(selected, encode);
  assert Image_set(selected, encode) == SetCoverToCDPCSetTypes(S, selected);
  forall candidate | candidate in SetCoverToCDPCSetTypes(S, selected)
    ensures multiplicity[candidate] == 1
  {
    var question :| question in selected && SetCoverToCDPCSetCandidate(S, question) == candidate;
    assert candidate[{}];
    reveal SetCoverToCDPCCandidateMultiplicity();
  }
  multiplicity_sum_constant(SetCoverToCDPCSetTypes(S, selected), multiplicity, 1);
}

// Exact mass after false answers, kept opaque so MultiplicitySum matches a single term
// while still exposing its arithmetic value.
ghost function {:opaque} SetCoverToCDPCFalseMass(elements:nat, omega:nat, sets:nat): (total:nat)
  ensures total == omega * elements + omega * omega + sets
{ omega * elements + omega * omega + sets }

// Combine the three masses independently of the maps that generate the candidate types.
lemma sc_cdpc_population_total<Q(!new)>(population:set<Candidate<Q>>, elements:set<Candidate<Q>>, sets:set<Candidate<Q>>,
    nullCandidate:Candidate<Q>, multiplicity:map<Candidate<Q>, nat>, elementMass:nat, setMass:nat, nullMass:nat, total:nat)
  requires population == elements + sets + {nullCandidate} && population <= multiplicity.Keys
  requires elements !! sets && (elements + sets) !! {nullCandidate}
  requires MultiplicitySum(elements, multiplicity, elementMass) && MultiplicitySum(sets, multiplicity, setMass)
  requires MultiplicitySum({nullCandidate}, multiplicity, nullMass)
  requires total == elementMass + nullMass + setMass
  ensures MultiplicitySum(population, multiplicity, total)
{
  multiplicity_sum_disjoint_union(elements, sets, multiplicity, elementMass, setMass);
  multiplicity_sum_disjoint_union(elements + sets, {nullCandidate}, multiplicity, elementMass + setMass, nullMass);
}

lemma {:isolate_assertions} sc_cdpc_false_population_sums<T(!new)>(U:set<T>, S:set<set<T>>, asked:set<set<T>>, omega:nat,
    fitness:map<Candidate<set<T>>, bool>, multiplicity:map<Candidate<set<T>>, nat>)
  requires SetCoverFamilyValid(U, S) && {} !in S && asked <= S && 0 < omega
  requires fitness.Keys == multiplicity.Keys
  requires SetCoverToCDPCFalsePopulation(U, S, {}) <= fitness.Keys
  requires forall candidate | candidate in SetCoverToCDPCFalsePopulation(U, S, {}) ::
    fitness[candidate] == (candidate == SetCoverToCDPCNullCandidate(S)) &&
    multiplicity[candidate] == SetCoverToCDPCCandidateMultiplicity(U, S, omega, candidate)
  ensures var population := SetCoverToCDPCFalsePopulation(U, S, asked);
    population <= multiplicity.Keys &&
    MultiplicitySum(population, multiplicity,
      SetCoverToCDPCFalseMass(|SetCoverToCDPCUncovered(U, asked)|, omega, |S - asked|)) &&
    FitSum(population, fitness, multiplicity, omega * omega) &&
    PrivateSum(population, {}, multiplicity, |S - asked|)
{
  var remaining := SetCoverToCDPCUncovered(U, asked);
  var elementMass:nat := omega * |remaining|;
  var nullMass:nat := omega * omega;
  var setMass:nat := |S - asked|;
  var elements := SetCoverToCDPCElementTypes(remaining, S);
  var sets := SetCoverToCDPCSetTypes(S, S - asked);
  var nullCandidate := SetCoverToCDPCNullCandidate(S);
  var population := SetCoverToCDPCFalsePopulation(U, S, asked);
  assert SetCoverToCDPCUncovered(U, {}) == U by { reveal SetCoverToCDPCUncovered(); }
  sc_cdpc_false_population_partition(U, S, asked, fitness);
  assert MultiplicitySum(elements, multiplicity, elementMass) by {
    forall u, v | u in remaining && v in U &&
        SetCoverToCDPCElementCandidate(S, u) == SetCoverToCDPCElementCandidate(S, v)
      ensures v in remaining
    {
      sc_cdpc_uncovered_same_answers(U, S, asked, u, v);
    }
    sc_cdpc_element_sum(U, S, remaining, omega, multiplicity);
  }
  assert MultiplicitySum(sets, multiplicity, setMass) by {
    sc_cdpc_remaining_set_sum(U, S, S - asked, omega, multiplicity);
  }
  assert MultiplicitySum({nullCandidate}, multiplicity, nullMass) by {
    assert multiplicity[nullCandidate] == nullMass by { reveal SetCoverToCDPCCandidateMultiplicity(); }
    multiplicity_sum_singleton(nullCandidate, multiplicity);
  }
  assert FitSum(population, fitness, multiplicity, nullMass) by {
    fit_sum_definition(population, fitness, multiplicity, nullMass, {nullCandidate});
  }
  assert PrivateSum(population, {}, multiplicity, setMass) by {
    private_sum_definition(population, {}, multiplicity, setMass, sets);
  }
  sc_cdpc_population_total(population, elements, sets, nullCandidate, multiplicity,
    elementMass, setMass, nullMass, SetCoverToCDPCFalseMass(|remaining|, omega, setMass));
}

// Scalar threshold inequalities

// Scalar facts used by both directions; they do not assume an interview or
// a candidate enumeration. omega=2*n*s satisfies these strict margins.
lemma sc_cdpc_omega_bounds(n:nat, s:nat)
  requires 0 < n && 0 < s
  ensures n * s < 2 * n * s && s < 2 * n * s
{
  nonnegative_product_monotonic(1, s, n, s);
  multiplication_associative(2, n, s);
}

// After j false answers, r original elements and s-j set types remain.
lemma sc_cdpc_false_privacy(n:nat, s:nat, k:nat, omega:nat, j:nat, r:nat)
  requires 0 < n && k < s && 0 < omega
  requires j <= k && r <= n
  ensures var total := r * omega + omega * omega + (s - j);
    SetCoverToCDPCPrivateLower(n, s, k, omega) * (total as real) <= ((s - j) as real) <= (total as real)
{
  var a := s - k;
  var remaining := s - j;
  var denominator := n * omega + omega * omega + a;
  var total := r * omega + omega * omega + remaining;
  nonnegative_product_monotonic(r, omega, n, omega);
  nonnegative_product_monotonic(a, r * omega + omega * omega, remaining, n * omega + omega * omega);
  assert a * total <= denominator * remaining;
  nat_rational_comparison(remaining, total, a, denominator);
  reveal SetCoverToCDPCPrivateLower();
}

// A true answer leaves one set type and r element generators, all unfit.
lemma sc_cdpc_true_privacy(n:nat, s:nat, k:nat, omega:nat, r:nat)
  requires 0 < n && k < s && 0 < omega
  requires r <= n && n * s <= omega
  ensures var total := r * omega + 1;
    SetCoverToCDPCPrivateLower(n, s, k, omega) * (total as real) <= 1.0 <= (total as real)
{
  var a := s - k;
  var denominator := n * omega + omega * omega + a;
  var total := r * omega + 1;
  nonnegative_product_monotonic(a, r, s, n);
  nonnegative_product_monotonic(a * r, omega, omega, omega);
  multiplication_associative(a, r, omega);
  multiplication_distributive(a, r * omega, 1);
  assert a * total <= denominator;
  nat_rational_comparison(1, total, a, denominator);
  reveal SetCoverToCDPCPrivateLower();
}

// More than k distinct false answers violate privacy, even when r is zero.
lemma sc_cdpc_false_privacy_limit(n:nat, s:nat, k:nat, omega:nat, j:nat, r:nat)
  requires 0 < n && k < j <= s && 0 < omega
  requires n * s < omega
  ensures var total := r * omega + omega * omega + (s - j);
    ((s - j) as real) < SetCoverToCDPCPrivateLower(n, s, k, omega) * (total as real)
{
  var a := s - k;
  var remaining := s - j;
  var denominator := n * omega + omega * omega + a;
  var total := r * omega + omega * omega + remaining;
  nonnegative_product_monotonic(n, remaining, n, s);
  assert n * remaining < omega;
  positive_nat_product_strict(omega, n * remaining, omega);
  assert (n * remaining) * omega < omega * omega;
  multiplication_associative(n, omega, remaining);
  multiplication_associative(n, remaining, omega);
  sc_cdpc_privacy_gap(omega * omega, n * omega, a, remaining);
  nat_multiplication_monotonic(a, omega * omega + remaining, total);
  assert denominator * remaining < a * total;
  nat_rational_comparison(remaining, total, a, denominator);
  reveal SetCoverToCDPCPrivateLower();
}

lemma sc_cdpc_privacy_gap(base:nat, extra:nat, a:nat, remaining:nat)
  requires remaining < a && extra * remaining < base
  ensures (extra + base + a) * remaining < a * (base + remaining)
{
  nonnegative_product_monotonic(1, base, a - remaining, base);
  multiplication_distributive(base, a - remaining, remaining);
  multiplication_distributive(a, base, remaining);
  multiplication_distributive(remaining, extra + base, a);
  multiplication_distributive(remaining, extra, base);
}

// On the null candidate's path classification is possible exactly when every
// original element has been eliminated. Only this path needs a k-question bound.
lemma sc_cdpc_false_classification(s:nat, omega:nat, j:nat, r:nat)
  requires 0 < s && s < omega && j <= s
  ensures var total := r * omega + omega * omega + (s - j);
    (SetCoverToCDPCFitnessUpper(s, omega) * (total as real) <= ((omega * omega) as real)) == (r == 0)
  ensures 0 < omega * omega
{
  var square := omega * omega;
  var total := r * omega + square + (s - j);
  if r > 0 {
    nonnegative_product_monotonic(1, omega, r, omega);
    assert square + s < total;
    assert square * (square + s) < square * total;
  } else {
    assert total <= square + s;
    nat_multiplication_monotonic(square, total, square + s);
  }
  nat_rational_comparison(square, total, square, square + s);
  reveal SetCoverToCDPCFitnessUpper();
}

// Forward and backward interview proofs

// Read the privacy lower bound using the known weighted sums for a single question.
lemma sc_cdpc_private_lower_bound<Q(!new)>(m:CDPCModel<Q>, p:set<Candidate<Q>>, q:Q, total:nat, mass:nat)
  requires p != {} && p <= m.multiplicity.Keys && q in m.privateQuestions
  requires PrivateSafe(p, m.multiplicity, m.privateQuestions, m.thresholds.privateLower, m.thresholds.privateUpper)
  requires MultiplicitySum(p, m.multiplicity, total) && PrivateSum(p, q, m.multiplicity, mass)
  ensures m.thresholds.privateLower * (total as real) <= (mass as real)
{
  var t :| MultiplicitySum(p, m.multiplicity, t) && forall question | question in m.privateQuestions ::
    exists v:nat :: PrivateSum(p, question, m.multiplicity, v) &&
      m.thresholds.privateLower * (t as real) <= (v as real) <= m.thresholds.privateUpper * (t as real);
  var v :| PrivateSum(p, q, m.multiplicity, v) &&
    m.thresholds.privateLower * (t as real) <= (v as real) <= m.thresholds.privateUpper * (t as real);
  multiplicity_sum_unique(p, m.multiplicity, total, t);
  private_sum_unique(p, q, m.multiplicity, mass, v);
}

// Use the weighted sums as the witnesses in the two CDPC predicates.
lemma sc_cdpc_false_mass_semantics<Q(!new)>(m:CDPCModel<Q>, p:set<Candidate<Q>>, n:nat, s:nat, k:nat, j:nat, r:nat,
    omega:nat, total:nat, fit:nat, privateMass:nat)
  requires 0 < n && k < s && j <= s && r <= n && omega == 2 * n * s && 0 < omega
  requires privateMass == s - j && fit == omega * omega && total == SetCoverToCDPCFalseMass(r, omega, privateMass)
  requires m.thresholds == CDPCThresholds(SetCoverToCDPCPrivateLower(n, s, k, omega), 1.0, 0.0, SetCoverToCDPCFitnessUpper(s, omega))
  requires p != {} && p <= m.fitness.Keys && p <= m.multiplicity.Keys
  requires MultiplicitySum(p, m.multiplicity, total) && FitSum(p, m.fitness, m.multiplicity, fit)
  requires m.privateQuestions != {} && forall q | q in m.privateQuestions :: PrivateSum(p, q, m.multiplicity, privateMass)
  ensures PrivateSafe(p, m.multiplicity, m.privateQuestions, m.thresholds.privateLower, m.thresholds.privateUpper) <==> j <= k
  ensures ClassificationDecided(p, m.fitness, m.multiplicity, m.thresholds.fitnessLower, m.thresholds.fitnessUpper) <==> r == 0
{
  sc_cdpc_omega_bounds(n, s);
  sc_cdpc_false_classification(s, omega, j, r);
  assert total == r * omega + omega * omega + (s - j);
  if j <= k {
    sc_cdpc_false_privacy(n, s, k, omega, j, r);
  } else if PrivateSafe(p, m.multiplicity, m.privateQuestions, m.thresholds.privateLower, m.thresholds.privateUpper) {
    sc_cdpc_false_privacy_limit(n, s, k, omega, j, r);
    var q :| q in m.privateQuestions;
    sc_cdpc_private_lower_bound(m, p, q, total, privateMass);
  }
  if ClassificationDecided(p, m.fitness, m.multiplicity, 0.0, m.thresholds.fitnessUpper) {
    var t, f :| MultiplicitySum(p, m.multiplicity, t) && FitSum(p, m.fitness, m.multiplicity, f) &&
      ((f as real) <= 0.0 || m.thresholds.fitnessUpper * (t as real) <= (f as real));
    multiplicity_sum_unique(p, m.multiplicity, total, t);
    fit_sum_unique(p, m.fitness, m.multiplicity, fit, f);
  }
}

// On the null path privacy bounds the number of questions and classification detects coverage.
lemma {:isolate_assertions} sc_cdpc_false_prefix<T(!new)>(U:set<T>, S:set<set<T>>, k:nat, asked:set<set<T>>)
  requires SetCoverFamilyValid(U, S) && {} !in S && k < |S| && asked <= S
  ensures var m := SetCoverToCDPCNontrivial(SetSystemModel(U, S, k));
    var p := SetCoverToCDPCFalsePopulation(U, S, asked);
    p != {} && p <= m.fitness.Keys && p <= m.multiplicity.Keys &&
    (PrivateSafe(p, m.multiplicity, m.privateQuestions, m.thresholds.privateLower, m.thresholds.privateUpper) <==> |asked| <= k) &&
    (ClassificationDecided(p, m.fitness, m.multiplicity, m.thresholds.fitnessLower, m.thresholds.fitnessUpper) <==> IsCover(U, asked))
{
  var remaining := SetCoverToCDPCUncovered(U, asked);
  assert IsCover(U, asked) <==> remaining == {} by {
    reveal SetCoverToCDPCUncovered();
    if remaining == {} {
      forall e | e in U ensures exists s | s in asked :: e in s {
        assert e !in remaining;
      }
    }
  }
  var m := SetCoverToCDPCNontrivial(SetSystemModel(U, S, k));
  var p := SetCoverToCDPCFalsePopulation(U, S, asked);
  sc_cdpc_root_population(U, S, k);
  sc_cdpc_omega_bounds(|U|, |S|);
  var omega:nat := 2 * |U| * |S|;
  var fit:nat := omega * omega;
  subset_cardinality_bound_set(remaining, U);
  assert S == (S - asked) + asked && (S - asked) !! asked;
  assert |S - asked| == |S| - |asked|;
  var total := SetCoverToCDPCFalseMass(|remaining|, omega, |S - asked|);
  sc_cdpc_false_population_sums(U, S, asked, omega, m.fitness, m.multiplicity);
  sc_cdpc_false_mass_semantics(m, p, |U|, |S|, k, |asked|, |remaining|, omega, total, fit, |S - asked|);
}

// Combine the two disjoint masses and supply the witnesses for a terminal branch.
lemma sc_cdpc_true_leaf_semantics<Q(!new)>(model:CDPCModel<Q>, child:set<Candidate<Q>>, elements:set<Candidate<Q>>,
    selected:Candidate<Q>, elementMass:nat, total:nat)
  requires total == elementMass + 1
  requires child == elements + {selected} && selected !in elements
  requires child <= model.fitness.Keys && child <= model.multiplicity.Keys
  requires MultiplicitySum(elements, model.multiplicity, elementMass) && MultiplicitySum({selected}, model.multiplicity, 1)
  requires FitSum(child, model.fitness, model.multiplicity, 0)
  requires forall p | p in model.privateQuestions :: PrivateSum(child, p, model.multiplicity, 1)
  requires model.thresholds.privateLower * (total as real) <= 1.0 <= (total as real)
  requires model.thresholds.privateUpper == 1.0
  requires model.thresholds.fitnessLower == 0.0
  ensures CDPCBranch(model.fitness, model.multiplicity, model.privateQuestions, model.thresholds, child, End)
{
  multiplicity_sum_disjoint_union(elements, {selected}, model.multiplicity, elementMass, 1);
  assert MultiplicitySum(child, model.multiplicity, elementMass + 1);
  assert PrivateSafe(child, model.multiplicity, model.privateQuestions, model.thresholds.privateLower, model.thresholds.privateUpper);
  assert ClassificationDecided(child, model.fitness, model.multiplicity, 0.0, model.thresholds.fitnessUpper);
  reveal CDPCBranch(), CDPCInterviewSemantics();
}

// The first true answer retains one private set candidate and the as-yet uncovered elements of q.
lemma {:isolate_assertions} sc_cdpc_true_leaf<T(!new)>(U:set<T>, S:set<set<T>>, k:nat, asked:set<set<T>>, q:set<T>)
  requires SetCoverFamilyValid(U, S) && {} !in S && k < |S| && asked <= S && q in S - asked
  ensures FilterCandidates(SetCoverToCDPCFalsePopulation(U, S, asked), q, true) ==
    SetCoverToCDPCElementTypes(SetCoverToCDPCUncovered(U, asked) * q, S) + {SetCoverToCDPCSetCandidate(S, q)}
  ensures var model := SetCoverToCDPCNontrivial(SetSystemModel(U, S, k));
    var child := FilterCandidates(SetCoverToCDPCFalsePopulation(U, S, asked), q, true);
    child <= model.fitness.Keys && child <= model.multiplicity.Keys &&
    CDPCBranch(model.fitness, model.multiplicity, model.privateQuestions, model.thresholds, child, End)
{
  var model := SetCoverToCDPCNontrivial(SetSystemModel(U, S, k));
  var omega := 2 * |U| * |S|;
  sc_cdpc_root_population(U, S, k);
  sc_cdpc_omega_bounds(|U|, |S|);
  var remaining := SetCoverToCDPCUncovered(U, asked);
  var survivors := remaining * q;
  assert survivors <= U;
  subset_cardinality_bound_set(survivors, U);
  sc_cdpc_true_privacy(|U|, |S|, k, omega, |survivors|);
  var elementMass:nat := |survivors| * omega;
  var total:nat := elementMass + 1;
  assert model.thresholds.privateLower * (total as real) <= 1.0 <= (total as real);
  var elements := SetCoverToCDPCElementTypes(survivors, S);
  var selected := SetCoverToCDPCSetCandidate(S, q);
  var child := FilterCandidates(SetCoverToCDPCFalsePopulation(U, S, asked), q, true);
  assert FilterCandidates(SetCoverToCDPCElementTypes(remaining, S), q, true) == elements;
  assert FilterCandidates(SetCoverToCDPCSetTypes(S, S - asked), q, true) == {selected};
  assert child == elements + {selected};
  assert SetCoverToCDPCUncovered(U, {}) == U by { reveal SetCoverToCDPCUncovered(); }
  assert child <= model.fitness.Keys;

  assert MultiplicitySum(elements, model.multiplicity, elementMass) by {
    forall u, v | u in survivors && v in U &&
        SetCoverToCDPCElementCandidate(S, u) == SetCoverToCDPCElementCandidate(S, v)
      ensures v in survivors
    {
      assert SetCoverToCDPCElementCandidate(S, u)[q] && SetCoverToCDPCElementCandidate(S, v)[q];
      sc_cdpc_uncovered_same_answers(U, S, asked, u, v);
    }
    sc_cdpc_element_sum(U, S, survivors, omega, model.multiplicity);
  }
  assert MultiplicitySum({selected}, model.multiplicity, 1) by {
    assert model.multiplicity[selected] == 1 by { reveal SetCoverToCDPCCandidateMultiplicity(); }
    multiplicity_sum_singleton(selected, model.multiplicity);
  }
  assert elements !! {selected};
  multiplicity_sum_empty(model.multiplicity);
  fit_sum_definition(child, model.fitness, model.multiplicity, 0, {});
  private_sum_definition(child, {}, model.multiplicity, 1, {selected});
  assert forall p | p in model.privateQuestions :: PrivateSum(child, p, model.multiplicity, 1);
  sc_cdpc_true_leaf_semantics(model, child, elements, selected, elementMass, total);
}

// A source cover yields the specific interview used by the forward direction.
lemma sc_cdpc_cover_interview_certificate<T(!new)>(U:set<T>, S:set<set<T>>, k:nat, cover:set<set<T>>)
  requires SetCoverValidInstance(SetSystemModel(U, S, k))
  requires {} !in S
  requires k < |S|
  requires SetCoverCertificate(SetSystemModel(U, S, k), cover)
  ensures var r := SetCoverToCDPCNontrivial(SetSystemModel(U, S, k));
    CDPCCertificate(r, SetCoverToCDPCInterview(cover, r.questions))
{
  sc_cdpc_root_population(U, S, k);
  sc_cdpc_cover_suffix(U, S, k, cover, {});
  var m := SetCoverToCDPCNontrivial(SetSystemModel(U, S, k));
  assert cover - {} == cover && m.questions - {} == m.questions;
  assert m.fitness.Keys != {};
  assert CDPCBranch(m.fitness, m.multiplicity, m.privateQuestions, m.thresholds, m.fitness.Keys, SetCoverToCDPCInterview(cover, m.questions));
  reveal CDPCBranch();
}

// After false answers to asked, the remaining cover supplies the rest of the interview.
lemma {:isolate_assertions} sc_cdpc_cover_suffix<T(!new)>(U:set<T>, S:set<set<T>>, k:nat, cover:set<set<T>>, asked:set<set<T>>)
  requires SetCoverFamilyValid(U, S) && {} !in S && k < |S|
  requires SetCoverCertificate(SetSystemModel(U, S, k), cover) && asked <= cover
  ensures var m := SetCoverToCDPCNontrivial(SetSystemModel(U, S, k));
    var p := SetCoverToCDPCFalsePopulation(U, S, asked);
    p <= m.fitness.Keys && p <= m.multiplicity.Keys &&
    CDPCBranch(m.fitness, m.multiplicity, m.privateQuestions, m.thresholds, p, SetCoverToCDPCInterview(cover - asked, m.questions - asked))
  decreases |cover - asked|
{
  var m := SetCoverToCDPCNontrivial(SetSystemModel(U, S, k));
  var rest := cover - asked;
  var available := m.questions - asked;
  var tree := SetCoverToCDPCInterview(rest, available);
  subset_cardinality_bound_set(asked, cover);
  sc_cdpc_false_prefix(U, S, k, asked);
  if rest == {} {
    assert asked == cover && tree.End?;
  } else {
    assert tree.Ask?;
    var q := tree.question;
    assert q in rest && tree.trueBranch.End?;
    assert tree.falseBranch == SetCoverToCDPCInterview(rest - {q}, available - {q});
    sc_cdpc_true_leaf(U, S, k, asked, q);
    sc_cdpc_false_population_step(U, S, asked, q);
    assert cover - (asked + {q}) == rest - {q} && m.questions - (asked + {q}) == available - {q};
    sc_cdpc_cover_suffix(U, S, k, cover, asked + {q});
  }
  reveal CDPCBranch(), CDPCInterviewSemantics();
}

// A reachable false answer to a private question has zero private mass and positive total.
lemma sc_cdpc_private_false_impossible<Q(!new)>(m:CDPCModel<Q>, p:set<Candidate<Q>>, q:Q)
  requires CDPCValidInstance(m) && p != {} && p <= m.multiplicity.Keys && q in m.privateQuestions
  requires m.thresholds.privateLower > 0.0 && forall c | c in p :: q in c && !c[q]
  requires PrivateSafe(p, m.multiplicity, m.privateQuestions, m.thresholds.privateLower, m.thresholds.privateUpper)
  ensures false
{
  var t :| MultiplicitySum(p, m.multiplicity, t);
  multiplicity_sum_empty(m.multiplicity);
  private_sum_definition(p, q, m.multiplicity, 0, {});
  sc_cdpc_private_lower_bound(m, p, q, t, 0);
  assert t > 0 by {
    reveal MultiplicitySum();
    var rows :| multiset(rows) == multiset(p) &&
      (forall c | c in rows :: c in m.multiplicity.Keys) && t == SequenceMultiplicitySum(rows, m.multiplicity);
    assert rows != [] && rows[0] in p;
    assert m.multiplicity[rows[0]] > 0;
  }
}

// Extract a small cover by following only the null candidate's false path.
lemma sc_cdpc_extract_cover<T(!new)>(U:set<T>, S:set<set<T>>, k:nat, interview:InterviewModel<set<T>>)
  requires SetCoverValidInstance(SetSystemModel(U, S, k))
  requires {} !in S
  requires k < |S|
  requires var r := SetCoverToCDPCNontrivial(SetSystemModel(U, S, k));
    CDPCCertificate(r, interview)
  ensures exists cover:set<set<T>> :: SetCoverCertificate(SetSystemModel(U, S, k), cover)
{
  sc_cdpc_root_population(U, S, k);
  var m := SetCoverToCDPCNontrivial(SetSystemModel(U, S, k));
  assert m.questions - {} == m.questions;
  sc_cdpc_extract_suffix(U, S, k, {}, interview);
}

// Only the false child is needed. Its terminal population certifies both cover conditions.
lemma {:isolate_assertions} sc_cdpc_extract_suffix<T(!new)>(U:set<T>, S:set<set<T>>, k:nat, asked:set<set<T>>, tree:InterviewModel<set<T>>)
  requires SetCoverFamilyValid(U, S) && {} !in S && k < |S| && asked <= S
  requires var m := SetCoverToCDPCNontrivial(SetSystemModel(U, S, k));
    var p := SetCoverToCDPCFalsePopulation(U, S, asked);
    InterviewFits(tree, m.questions - asked) && p != {} && p <= m.fitness.Keys && p <= m.multiplicity.Keys &&
    CDPCInterviewSemantics(m.fitness, m.multiplicity, m.privateQuestions, m.thresholds, p, tree)
  ensures exists cover:set<set<T>> :: SetCoverCertificate(SetSystemModel(U, S, k), cover)
  decreases tree
{
  var m := SetCoverToCDPCNontrivial(SetSystemModel(U, S, k));
  var p := SetCoverToCDPCFalsePopulation(U, S, asked);
  reveal CDPCInterviewSemantics(), CDPCBranch(), InterviewFits();
  if tree.End? {
    sc_cdpc_false_prefix(U, S, k, asked);
    assert SetCoverCertificate(SetSystemModel(U, S, k), asked);
  } else {
    var q := tree.question;
    var child := FilterCandidates(p, q, false);
    assert SetCoverToCDPCNullCandidate(S) in child;
    if q == {} {
      sc_cdpc_root_population(U, S, k);
      sc_cdpc_private_false_impossible(m, child, q);
    } else {
      sc_cdpc_false_population_step(U, S, asked, q);
      assert m.questions - (asked + {q}) == (m.questions - asked) - {q};
      sc_cdpc_extract_suffix(U, S, k, asked + {q}, tree.falseBranch);
    }
  }
}
