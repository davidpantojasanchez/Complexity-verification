include "../Foundations/CollectionLaws.dfy"
include "CDPC.dfy"

// Establish validity at the construction boundary using the candidate domains.
lemma cdpc_valid_instance_definition<Q(!new)>(instance:CDPCModel<Q>)
  requires instance.fitness.Keys == instance.multiplicity.Keys && instance.fitness.Keys != {}
  requires instance.privateQuestions <= instance.questions
  requires forall candidate | candidate in instance.fitness.Keys ::
    candidate.Keys == instance.questions && instance.multiplicity[candidate] > 0
  requires 0.0 <= instance.thresholds.privateLower <= instance.thresholds.privateUpper <= 1.0
  requires 0.0 <= instance.thresholds.fitnessLower <= instance.thresholds.fitnessUpper <= 1.0
  ensures CDPCValidInstance(instance)
{
}

lemma fit_sum_definition<Q(!new)>(candidates:set<Candidate<Q>>, fitness:map<Candidate<Q>, bool>, multiplicity:map<Candidate<Q>, nat>, sum:nat, filtered:set<Candidate<Q>>)
  requires candidates <= multiplicity.Keys
  requires filtered ==
    (set candidate | candidate in candidates &&
                     candidate in fitness && fitness[candidate] :: candidate)
  requires MultiplicitySum(filtered, multiplicity, sum)
  ensures FitSum(candidates, fitness, multiplicity, sum)
{
  reveal FitSum();
}

lemma private_sum_definition<Q(!new)>(candidates:set<Candidate<Q>>, privateQuestion:Q, multiplicity:map<Candidate<Q>, nat>, sum:nat, filtered:set<Candidate<Q>>)
  requires candidates <= multiplicity.Keys
  requires filtered ==
    (set candidate | candidate in candidates &&
                     privateQuestion in candidate && candidate[privateQuestion] :: candidate)
  requires MultiplicitySum(filtered, multiplicity, sum)
  ensures PrivateSum(candidates, privateQuestion, multiplicity, sum)
{
  reveal PrivateSum();
}

// Small proof-facing boundaries for the recursive definitions.
lemma multiplicity_sum_empty<Q(!new)>(multiplicity:map<Candidate<Q>, nat>)
  ensures MultiplicitySum({}, multiplicity, 0)
{
  reveal MultiplicitySum();
  var enumeration:seq<Candidate<Q>> := [];
  var empty:set<Candidate<Q>> := {};
  assert multiset(enumeration) == multiset(empty);
  reveal SequenceMultiplicitySum();
  assert 0 == SequenceMultiplicitySum(enumeration, multiplicity);
  assert exists enumeration':seq<Candidate<Q>> |
    multiset(enumeration') == multiset(empty) &&
    (forall candidate | candidate in enumeration' :: candidate in multiplicity.Keys) ::
    0 == SequenceMultiplicitySum(enumeration', multiplicity);
}

lemma multiplicity_sum_singleton<Q(!new)>(candidate:Candidate<Q>, multiplicity:map<Candidate<Q>, nat>)
  requires candidate in multiplicity.Keys
  ensures MultiplicitySum(
    {candidate}, multiplicity, multiplicity[candidate])
{
  reveal MultiplicitySum();
  assert multiset([candidate]) == multiset({candidate});
  reveal SequenceMultiplicitySum();
  assert SequenceMultiplicitySum([candidate], multiplicity) ==
         multiplicity[candidate];
  assert exists enumeration:seq<Candidate<Q>> |
    multiset(enumeration) == multiset({candidate}) &&
    (forall enumerated | enumerated in enumeration :: enumerated in multiplicity.Keys) ::
    multiplicity[candidate] ==
      SequenceMultiplicitySum(enumeration, multiplicity);
}

lemma {:isolate_assertions} cdpc_subtree_node_count_bound<Q(!new)>(
    fitness:map<Candidate<Q>, bool>, multiplicity:map<Candidate<Q>, nat>,
    privateQuestions:set<Q>, thresholds:CDPCThresholds<real>, candidates:set<Candidate<Q>>,
    remaining:set<Q>, tree:InterviewModel<Q>)
  decreases tree
  requires candidates <= fitness.Keys && candidates <= multiplicity.Keys
  requires forall c | c in candidates :: remaining <= c.Keys
  requires InterviewFits(tree, remaining)
  requires if candidates == {} then tree.End? else
    CDPCInterviewSemantics(fitness, multiplicity, privateQuestions,
      thresholds, candidates, tree)
  ensures InterviewNodes(tree) <= 2*|candidates|*|remaining| + 1
{
  reveal InterviewNodes(), InterviewFits(), CDPCInterviewSemantics(), CDPCBranch();
  if tree.Ask? {
    var q := tree.question;
    var left := FilterCandidates(candidates, q, true);
    var right := FilterCandidates(candidates, q, false);
    assert left + right == candidates;
    assert left * right == {};
    assert |left| + |right| == |candidates|;
    cdpc_subtree_node_count_bound(fitness, multiplicity, privateQuestions,
      thresholds,
      left, remaining - {q}, tree.trueBranch);
    cdpc_subtree_node_count_bound(fitness, multiplicity, privateQuestions,
      thresholds,
      right, remaining - {q}, tree.falseBranch);
    assert |remaining - {q}| == |remaining| - 1;
    cdpc_node_count_bound(|left|, |right|, |candidates|, |remaining|,
      InterviewNodes(tree.trueBranch), InterviewNodes(tree.falseBranch));
  }
}

lemma cdpc_node_count_bound(left:nat, right:nat, population:nat, questions:nat, a:nat, b:nat)
  requires a <= 2*left*(questions-1)+1
  requires b <= 2*right*(questions-1)+1
  requires left + right == population && population > 0 && questions > 0
  ensures 1+a+b <= 2*population*questions+1
{
  assert 2*left*(questions-1)+2*right*(questions-1) == 2*population*(questions-1);
  assert 2*population*(questions-1) == 2*population*questions-2*population;
}

lemma cdpc_certificate_node_count_bound<Q(!new)>(instance:CDPCModel<Q>, tree:InterviewModel<Q>)
  requires CDPCValidInstance(instance)
  requires CDPCCertificate(instance, tree)
  ensures InterviewNodes(tree) <= 2*|instance.fitness.Keys|*|instance.questions|+1
{
  cdpc_subtree_node_count_bound(instance.fitness, instance.multiplicity, instance.privateQuestions,
    instance.thresholds, instance.fitness.Keys, instance.questions, tree);
}

// Enumeration and uniqueness laws shared by verification and reductions.
lemma sequence_multiplicity_sum_concat<Q(!new)>(
    left:seq<Candidate<Q>>,
    right:seq<Candidate<Q>>,
    multiplicity:map<Candidate<Q>, nat>)
  decreases |left|
  requires forall candidate | candidate in left + right ::
    candidate in multiplicity.Keys
  ensures SequenceMultiplicitySum(left + right, multiplicity) ==
          SequenceMultiplicitySum(left, multiplicity) +
          SequenceMultiplicitySum(right, multiplicity)
{
  if left == [] {
    assert left + right == right;
    reveal SequenceMultiplicitySum();
  } else {
    assert (left + right)[0] == left[0];
    assert (left + right)[1..] == left[1..] + right;
    sequence_multiplicity_sum_concat(left[1..], right, multiplicity);
    calc {
      SequenceMultiplicitySum(left + right, multiplicity);
      == {
        reveal SequenceMultiplicitySum();
      }
      multiplicity[left[0]] +
        SequenceMultiplicitySum(left[1..] + right, multiplicity);
      ==
      multiplicity[left[0]] +
         SequenceMultiplicitySum(left[1..], multiplicity) +
         SequenceMultiplicitySum(right, multiplicity);
      == {
        reveal SequenceMultiplicitySum();
      }
      SequenceMultiplicitySum(left, multiplicity) +
        SequenceMultiplicitySum(right, multiplicity);
    }
  }
}


lemma sequence_multiplicity_sum_remove_at<Q(!new)>(
    values:seq<Candidate<Q>>,
    index:nat,
    multiplicity:map<Candidate<Q>, nat>)
  requires index < |values|
  requires forall candidate | candidate in values ::
    candidate in multiplicity.Keys
  ensures SequenceMultiplicitySum(values, multiplicity) ==
          multiplicity[values[index]] +
          SequenceMultiplicitySum(values[..index] + values[index + 1..], multiplicity)
{
  var prefix := values[..index];
  var suffix := values[index + 1..];
  assert values == prefix + ([values[index]] + suffix);
  sequence_multiplicity_sum_concat(prefix, [values[index]] + suffix, multiplicity);
  sequence_multiplicity_sum_concat(prefix, suffix, multiplicity);
}


lemma sequence_multiplicity_sum_permutation<Q(!new)>(
    first:seq<Candidate<Q>>,
    second:seq<Candidate<Q>>,
    multiplicity:map<Candidate<Q>, nat>)
  decreases |first|
  requires multiset(first) == multiset(second)
  requires forall candidate | candidate in first + second ::
    candidate in multiplicity.Keys
  ensures SequenceMultiplicitySum(first, multiplicity) ==
          SequenceMultiplicitySum(second, multiplicity)
{
  if first != [] {
    var candidate := first[0];
    assert candidate in first;
    assert multiset(first)[candidate] > 0;
    assert multiset(second)[candidate] > 0;
    assert candidate in second;
    var index :| 0 <= index < |second| && second[index] == candidate;
    var secondWithout := second[..index] + second[index + 1..];

    assert second == second[..index] + [candidate] + second[index + 1..];
    assert first == [candidate] + first[1..];
    assert multiset(first) == multiset{candidate} + multiset(first[1..]);
    assert multiset(second) == multiset{candidate} + multiset(secondWithout);
    assert multiset{candidate} + multiset(first[1..]) ==
           multiset{candidate} + multiset(secondWithout);
    cancellation_multiset(
      multiset{candidate}, multiset(first[1..]), multiset(secondWithout));
    assert forall element | element in first[1..] + secondWithout ::
      element in multiplicity.Keys;
    sequence_multiplicity_sum_permutation(first[1..], secondWithout, multiplicity);
    sequence_multiplicity_sum_remove_at(second, index, multiplicity);
    assert SequenceMultiplicitySum(first, multiplicity) ==
           multiplicity[candidate] +
           SequenceMultiplicitySum(first[1..], multiplicity) by {
      reveal SequenceMultiplicitySum();
    }
    calc {
      SequenceMultiplicitySum(first, multiplicity);
      == multiplicity[candidate] +
         SequenceMultiplicitySum(first[1..], multiplicity);
      == multiplicity[candidate] +
         SequenceMultiplicitySum(secondWithout, multiplicity);
      == SequenceMultiplicitySum(second, multiplicity);
    }
  }
}


// Uniqueness of total, fitness and private-answer sums for semantic comparisons.

lemma multiplicity_sum_unique<Q(!new)>(
    candidates:set<Candidate<Q>>,
    multiplicity:map<Candidate<Q>, nat>,
    first:nat,
    second:nat)
  requires candidates <= multiplicity.Keys
  requires MultiplicitySum(candidates, multiplicity, first)
  requires MultiplicitySum(candidates, multiplicity, second)
  ensures first == second
{
  reveal MultiplicitySum();
  var firstEnumeration :| multiset(firstEnumeration) == multiset(candidates) &&
    (forall candidate | candidate in firstEnumeration :: candidate in multiplicity.Keys) &&
    first == SequenceMultiplicitySum(firstEnumeration, multiplicity);
  var secondEnumeration :| multiset(secondEnumeration) == multiset(candidates) &&
    (forall candidate | candidate in secondEnumeration :: candidate in multiplicity.Keys) &&
    second == SequenceMultiplicitySum(secondEnumeration, multiplicity);
  sequence_multiplicity_sum_permutation(firstEnumeration, secondEnumeration, multiplicity);
}


lemma fit_sum_unique<Q(!new)>(
    candidates:set<Candidate<Q>>,
    fitness:map<Candidate<Q>, bool>,
    multiplicity:map<Candidate<Q>, nat>,
    first:nat,
    second:nat)
  requires candidates <= multiplicity.Keys
  requires FitSum(candidates, fitness, multiplicity, first)
  requires FitSum(candidates, fitness, multiplicity, second)
  ensures first == second
{
  reveal FitSum();
  multiplicity_sum_unique(
    set candidate | candidate in candidates &&
                    candidate in fitness && fitness[candidate] :: candidate,
    multiplicity, first, second);
}


lemma private_sum_unique<Q(!new)>(
    candidates:set<Candidate<Q>>,
    question:Q,
    multiplicity:map<Candidate<Q>, nat>,
    first:nat,
    second:nat)
  requires candidates <= multiplicity.Keys
  requires PrivateSum(candidates, question, multiplicity, first)
  requires PrivateSum(candidates, question, multiplicity, second)
  ensures first == second
{
  reveal PrivateSum();
  multiplicity_sum_unique(
    set candidate | candidate in candidates &&
                    question in candidate && candidate[question] :: candidate,
    multiplicity, first, second);
}


// Sum extension and iteration progress used by the executable counting loops.

lemma multiplicity_sum_add<Q(!new)>(
    candidates:set<Candidate<Q>>,
    candidate:Candidate<Q>,
    multiplicity:map<Candidate<Q>, nat>,
    sum:nat)
  requires candidates <= multiplicity.Keys
  requires candidate in multiplicity.Keys
  requires candidate !in candidates
  requires MultiplicitySum(candidates, multiplicity, sum)
  ensures MultiplicitySum(
    candidates + {candidate}, multiplicity, sum + multiplicity[candidate])
{
  reveal MultiplicitySum();
  var enumeration :| multiset(enumeration) == multiset(candidates) &&
    (forall element | element in enumeration :: element in multiplicity.Keys) &&
    sum == SequenceMultiplicitySum(enumeration, multiplicity);
  sequence_multiplicity_sum_concat(enumeration, [candidate], multiplicity);
  assert multiset(enumeration + [candidate]) ==
         multiset(candidates + {candidate});
}

// Disjoint populations compose without choosing a canonical enumeration.
lemma multiplicity_sum_disjoint_union<Q(!new)>(left:set<Candidate<Q>>, right:set<Candidate<Q>>,
    multiplicity:map<Candidate<Q>, nat>, leftSum:nat, rightSum:nat)
  requires left+right <= multiplicity.Keys && left !! right
  requires MultiplicitySum(left, multiplicity, leftSum)
  requires MultiplicitySum(right, multiplicity, rightSum)
  ensures MultiplicitySum(left+right, multiplicity, leftSum+rightSum)
{
  reveal MultiplicitySum();
  var first :| multiset(first) == multiset(left) &&
    (forall candidate | candidate in first :: candidate in multiplicity.Keys) &&
    leftSum == SequenceMultiplicitySum(first, multiplicity);
  var second :| multiset(second) == multiset(right) &&
    (forall candidate | candidate in second :: candidate in multiplicity.Keys) &&
    rightSum == SequenceMultiplicitySum(second, multiplicity);
  sequence_multiplicity_sum_concat(first, second, multiplicity);
  assert multiset(first+second) == multiset(left+right);
}

lemma multiplicity_sum_constant<Q(!new)>(candidates:set<Candidate<Q>>, multiplicity:map<Candidate<Q>, nat>, weight:nat)
  requires candidates <= multiplicity.Keys
  requires forall candidate | candidate in candidates :: multiplicity[candidate] == weight
  ensures MultiplicitySum(candidates, multiplicity, weight*|candidates|)
  decreases |candidates|
{
  if candidates == {} {
    multiplicity_sum_empty(multiplicity);
  } else {
    var candidate :| candidate in candidates;
    multiplicity_sum_constant(candidates-{candidate}, multiplicity, weight);
    multiplicity_sum_add(candidates-{candidate}, candidate, multiplicity, weight*|candidates-{candidate}|);
    assert candidates == (candidates-{candidate})+{candidate};
    assert |candidates| == |candidates-{candidate}|+1;
    multiplication_distributive(weight, |candidates-{candidate}|, 1);
  }
}

// Count original generators, not distinct answer maps. A whole fiber is removed
// at each induction step, so coincident generators keep all their multiplicity.
lemma multiplicity_sum_fibers<T(!new), Q(!new)>(items:set<T>, encode:T -> Candidate<Q>,
    multiplicity:map<Candidate<Q>, nat>, weight:nat)
  requires (set item | item in items :: encode(item)) <= multiplicity.Keys
  requires forall candidate | candidate in (set item | item in items :: encode(item)) ::
    multiplicity[candidate] == weight*|set item | item in items && encode(item) == candidate|
  ensures MultiplicitySum((set item | item in items :: encode(item)), multiplicity, weight*|items|)
  decreases |items|
{
  var image := set item | item in items :: encode(item);
  if items == {} {
    assert image == {};
    assert weight*|items| == 0;
    multiplicity_sum_empty(multiplicity);
  } else {
    var item :| item in items;
    var candidate := encode(item);
    var fiber := set member | member in items && encode(member) == candidate;
    var remaining := items-fiber;
    var remainingImage := set member | member in remaining :: encode(member);
    assert item in fiber;
    assert remainingImage == image-{candidate};
    forall other | other in remainingImage
      ensures multiplicity[other] == weight*|set member | member in remaining && encode(member) == other|
    {
      assert (set member | member in remaining && encode(member) == other) ==
        (set member | member in items && encode(member) == other);
    }
    multiplicity_sum_fibers(remaining, encode, multiplicity, weight);
    multiplicity_sum_add(remainingImage, candidate, multiplicity, weight*|remaining|);
    assert fiber !! remaining && fiber+remaining == items;
    assert |items| == |fiber|+|remaining|;
    assert image == remainingImage+{candidate};
    multiplication_distributive(weight, |remaining|, |fiber|);
  }
}

// Label-bijection isomorphism for CDPC models and interviews.

// Relabeling definitions

ghost function {:opaque} RelabelCandidate<A, B>(candidate:Candidate<A>, f:map<A, B>): (relabeled:Candidate<B>)
  requires candidate.Keys <= f.Keys && InjectiveMap(f)
  ensures relabeled.Keys == ImageMap_set(candidate.Keys, f)
  ensures forall q | q in candidate.Keys :: f[q] in relabeled && relabeled[f[q]] == candidate[q]
{
  map q | q in candidate.Keys :: f[q] := candidate[q]
}

ghost function RelabelCandidateSet<A, B>(candidates:set<Candidate<A>>, f:map<A, B>):set<Candidate<B>>
  requires InjectiveMap(f)
  requires forall c | c in candidates :: c.Keys <= f.Keys
{
  set c | c in candidates :: RelabelCandidate(c, f)
}

ghost function {:opaque} RelabelCandidateMap<A, B, R>(table:map<Candidate<A>, R>, f:map<A, B>): (relabeled:map<Candidate<B>, R>)
  requires InjectiveMap(f)
  requires forall c | c in table.Keys :: c.Keys <= f.Keys
  ensures relabeled.Keys == RelabelCandidateSet(table.Keys, f)
  ensures forall c | c in table.Keys ::
    RelabelCandidate(c, f) in relabeled && relabeled[RelabelCandidate(c, f)] == table[c]
{
  assert forall c1, c2 | c1 in table.Keys && c2 in table.Keys && RelabelCandidate(c1, f) == RelabelCandidate(c2, f) :: c1 == c2 by {
    forall c1, c2 | c1 in table.Keys && c2 in table.Keys && RelabelCandidate(c1, f) == RelabelCandidate(c2, f)
      ensures c1 == c2
    {
      relabel_candidate_injective(c1, c2, f);
    }
  }
  map c | c in table.Keys :: RelabelCandidate(c, f) := table[c]
}

ghost function RelabelCDPCModel<A(!new), B>(instance:CDPCModel<A>, f:map<A, B>):CDPCModel<B>
  requires CDPCValidInstance(instance)
  requires instance.questions <= f.Keys && InjectiveMap(f)
{
  CDPCModel(
    ImageMap_set(instance.questions, f),
    RelabelCandidateMap(instance.fitness, f),
    RelabelCandidateMap(instance.multiplicity, f),
    ImageMap_set(instance.privateQuestions, f),
    instance.thresholds)
}

ghost function RelabelInterview<A, B>(tree:InterviewModel<A>, f:map<A, B>):InterviewModel<B>
  requires InterviewQuestions(tree) <= f.Keys
  decreases tree
{
  reveal InterviewQuestions();
  match tree
  case End => End
  case Ask(question, whenTrue, whenFalse) =>
    Ask(f[question], RelabelInterview(whenTrue, f), RelabelInterview(whenFalse, f))
}

// Relabeling lemmas

lemma relabel_candidate_inverse<A, B>(candidate:Candidate<A>, f:map<A, B>)
  requires candidate.Keys <= f.Keys && InjectiveMap(f)
  ensures RelabelCandidate(candidate, f).Keys <= InverseMap(f).Keys
  ensures RelabelCandidate(RelabelCandidate(candidate, f), InverseMap(f)) == candidate
{
  var inv := InverseMap(f);
  var r := RelabelCandidate(candidate, f);
  image_map_inverse_set(candidate.Keys, f);
  var back := RelabelCandidate(r, inv);
  assert back.Keys == candidate.Keys;
  forall q | q in candidate.Keys ensures back[q] == candidate[q] {
    assert f[q] in r && r[f[q]] == candidate[q];
    assert inv[f[q]] == q;
    assert back[inv[f[q]]] == r[f[q]];
  }
}

lemma relabel_candidate_injective<A, B>(first:Candidate<A>, second:Candidate<A>, f:map<A, B>)
  requires first.Keys <= f.Keys && second.Keys <= f.Keys && InjectiveMap(f)
  requires RelabelCandidate(first, f) == RelabelCandidate(second, f)
  ensures first == second
{
  relabel_candidate_inverse(first, f);
  relabel_candidate_inverse(second, f);
}

lemma relabel_candidate_map_inverse<A, B, R>(table:map<Candidate<A>, R>, f:map<A, B>)
  requires InjectiveMap(f)
  requires forall c | c in table.Keys :: c.Keys <= f.Keys
  ensures forall c' | c' in RelabelCandidateMap(table, f).Keys :: c'.Keys <= InverseMap(f).Keys
  ensures RelabelCandidateMap(RelabelCandidateMap(table, f), InverseMap(f)) == table
{
  var inv := InverseMap(f);
  var r := RelabelCandidateMap(table, f);
  forall c' | c' in r.Keys ensures c'.Keys <= inv.Keys {
    var c :| c in table.Keys && RelabelCandidate(c, f) == c';
    relabel_candidate_inverse(c, f);
  }
  var back := RelabelCandidateMap(r, inv);
  forall c | c in table.Keys ensures c in back.Keys && back[c] == table[c] {
    var c' := RelabelCandidate(c, f);
    relabel_candidate_inverse(c, f);
    assert c' in r.Keys && r[c'] == table[c];
    assert RelabelCandidate(c', inv) == c;
  }
  forall c | c in back.Keys ensures c in table.Keys {
    var c' :| c' in r.Keys && c == RelabelCandidate(c', inv);
    var c0 :| c0 in table.Keys && c' == RelabelCandidate(c0, f);
    relabel_candidate_inverse(c0, f);
    assert c == c0;
  }
}

lemma cdpc_relabel_valid<A(!new), B(!new)>(instance:CDPCModel<A>, f:map<A, B>)
  requires CDPCValidInstance(instance)
  requires instance.questions <= f.Keys && InjectiveMap(f)
  ensures CDPCValidInstance(RelabelCDPCModel(instance, f))
{
  var r := RelabelCDPCModel(instance, f);
  assert r.fitness.Keys == r.multiplicity.Keys;
  var sample :| sample in instance.fitness.Keys;
  assert RelabelCandidate(sample, f) in r.fitness.Keys;
  forall c' | c' in r.fitness.Keys
    ensures c'.Keys == r.questions && r.multiplicity[c'] > 0
  {
    var c :| c in instance.fitness.Keys && c' == RelabelCandidate(c, f);
    assert c.Keys == instance.questions && instance.multiplicity[c] > 0;
  }
  cdpc_valid_instance_definition(r);
}

lemma cdpc_relabel_inverse<A(!new), B(!new)>(instance:CDPCModel<A>, f:map<A, B>)
  requires CDPCValidInstance(instance)
  requires instance.questions <= f.Keys && InjectiveMap(f)
  ensures CDPCValidInstance(RelabelCDPCModel(instance, f))
  ensures RelabelCDPCModel(instance, f).questions <= InverseMap(f).Keys
  ensures RelabelCDPCModel(RelabelCDPCModel(instance, f), InverseMap(f)) == instance
{
  cdpc_relabel_valid(instance, f);
  image_map_inverse_set(instance.questions, f);
  image_map_inverse_set(instance.privateQuestions, f);
  relabel_candidate_map_inverse(instance.fitness, f);
  relabel_candidate_map_inverse(instance.multiplicity, f);
}

lemma relabel_interview_fits<A, B>(tree:InterviewModel<A>, remaining:set<A>, f:map<A, B>)
  requires remaining <= f.Keys && InjectiveMap(f)
  requires InterviewFits(tree, remaining)
  ensures InterviewQuestions(tree) <= f.Keys
  ensures InterviewFits(RelabelInterview(tree, f), ImageMap_set(remaining, f))
  decreases tree
{
  reveal InterviewFits(), InterviewQuestions();
  match tree
  case End =>
  case Ask(q, whenTrue, whenFalse) =>
    relabel_interview_fits(whenTrue, remaining - {q}, f);
    relabel_interview_fits(whenFalse, remaining - {q}, f);
    assert ImageMap_set(remaining - {q}, f) == ImageMap_set(remaining, f) - {f[q]};
}

lemma relabel_filter_candidates<A(!new), B(!new)>(
    candidates:set<Candidate<A>>, question:A, answer:bool, f:map<A, B>)
  requires InjectiveMap(f) && question in f.Keys
  requires forall c | c in candidates :: c.Keys <= f.Keys
  ensures FilterCandidates(RelabelCandidateSet(candidates, f), f[question], answer) ==
          RelabelCandidateSet(FilterCandidates(candidates, question, answer), f)
{
  var left := FilterCandidates(RelabelCandidateSet(candidates, f), f[question], answer);
  var right := RelabelCandidateSet(FilterCandidates(candidates, question, answer), f);
  forall c' | c' in left ensures c' in right {
    var c :| c in candidates && c' == RelabelCandidate(c, f);
    assert f[question] in c'.Keys;
    var q0 :| q0 in c.Keys && f[q0] == f[question];
    assert q0 == question;
    assert c[question] == c'[f[question]] == answer;
    assert c in FilterCandidates(candidates, question, answer);
  }
  forall c' | c' in right ensures c' in left {
    var c :| c in FilterCandidates(candidates, question, answer) && c' == RelabelCandidate(c, f);
    assert f[question] in c' && c'[f[question]] == answer;
  }
}

lemma relabel_sequence_multiplicity_sum<A(!new), B(!new)>(
    enumeration:seq<Candidate<A>>, multiplicity:map<Candidate<A>, nat>,
    f:map<A, B>, encode:Candidate<A> -> Candidate<B>)
  requires InjectiveMap(f)
  requires forall c | c in multiplicity.Keys :: c.Keys <= f.Keys
  requires forall c | c in enumeration :: c in multiplicity.Keys
  requires forall c | c in multiplicity.Keys :: encode(c) == RelabelCandidate(c, f)
  ensures forall c' | c' in MapSeq(enumeration, encode) :: c' in RelabelCandidateMap(multiplicity, f).Keys
  ensures SequenceMultiplicitySum(MapSeq(enumeration, encode), RelabelCandidateMap(multiplicity, f)) ==
          SequenceMultiplicitySum(enumeration, multiplicity)
  decreases |enumeration|
{
  if |enumeration| > 0 {
    relabel_sequence_multiplicity_sum(enumeration[1..], multiplicity, f, encode);
    var head := enumeration[0];
    var mapped := MapSeq(enumeration, encode);
    assert mapped == [encode(head)] + MapSeq(enumeration[1..], encode);
    assert mapped[0] == RelabelCandidate(head, f);
    assert mapped[1..] == MapSeq(enumeration[1..], encode);
  }
}

lemma relabel_multiplicity_sum<A(!new), B(!new)>(
    candidates:set<Candidate<A>>, multiplicity:map<Candidate<A>, nat>,
    sum:nat, f:map<A, B>)
  requires InjectiveMap(f)
  requires candidates <= multiplicity.Keys
  requires forall c | c in multiplicity.Keys :: c.Keys <= f.Keys
  requires MultiplicitySum(candidates, multiplicity, sum)
  ensures MultiplicitySum(RelabelCandidateSet(candidates, f), RelabelCandidateMap(multiplicity, f), sum)
{
  reveal MultiplicitySum();
  var enumeration :| multiset(enumeration) == multiset(candidates) &&
    (forall c | c in enumeration :: c in multiplicity.Keys) &&
    sum == SequenceMultiplicitySum(enumeration, multiplicity);
  var encode := (c:Candidate<A>) => if c.Keys <= f.Keys then RelabelCandidate(c, f) else map[];
  forall c1, c2 | c1 in candidates && c2 in candidates && encode(c1) == encode(c2)
    ensures c1 == c2
  {
    relabel_candidate_injective(c1, c2, f);
  }
  assert Image_set(candidates, encode) == RelabelCandidateSet(candidates, f);
  injective_map_seq_multiset(enumeration, candidates, encode);
  relabel_sequence_multiplicity_sum(enumeration, multiplicity, f, encode);
  var mapped := MapSeq(enumeration, encode);
  assert multiset(mapped) == multiset(RelabelCandidateSet(candidates, f));
  assert sum == SequenceMultiplicitySum(mapped, RelabelCandidateMap(multiplicity, f));
}

lemma relabel_fit_sum<A(!new), B(!new)>(
    candidates:set<Candidate<A>>, fitness:map<Candidate<A>, bool>,
    multiplicity:map<Candidate<A>, nat>, sum:nat, f:map<A, B>)
  requires InjectiveMap(f) && fitness.Keys == multiplicity.Keys
  requires candidates <= multiplicity.Keys
  requires forall c | c in multiplicity.Keys :: c.Keys <= f.Keys
  requires FitSum(candidates, fitness, multiplicity, sum)
  ensures FitSum(RelabelCandidateSet(candidates, f), RelabelCandidateMap(fitness, f), RelabelCandidateMap(multiplicity, f), sum)
{
  reveal FitSum();
  var filtered := set c | c in candidates && c in fitness && fitness[c] :: c;
  var rFiltered := set c' | c' in RelabelCandidateSet(candidates, f) &&
    c' in RelabelCandidateMap(fitness, f) && RelabelCandidateMap(fitness, f)[c'] :: c';
  assert rFiltered == RelabelCandidateSet(filtered, f) by {
    forall c' | c' in rFiltered ensures c' in RelabelCandidateSet(filtered, f) {
      var c :| c in candidates && c' == RelabelCandidate(c, f);
      assert RelabelCandidateMap(fitness, f)[c'] == fitness[c];
    }
    forall c' | c' in RelabelCandidateSet(filtered, f) ensures c' in rFiltered {
      var c :| c in filtered && c' == RelabelCandidate(c, f);
      assert RelabelCandidateMap(fitness, f)[c'] == fitness[c];
    }
  }
  relabel_multiplicity_sum(filtered, multiplicity, sum, f);
}

lemma relabel_private_sum<A(!new), B(!new)>(
    candidates:set<Candidate<A>>, question:A,
    multiplicity:map<Candidate<A>, nat>, sum:nat, f:map<A, B>)
  requires InjectiveMap(f) && question in f.Keys
  requires candidates <= multiplicity.Keys
  requires forall c | c in multiplicity.Keys :: c.Keys <= f.Keys
  requires PrivateSum(candidates, question, multiplicity, sum)
  ensures PrivateSum(RelabelCandidateSet(candidates, f), f[question], RelabelCandidateMap(multiplicity, f), sum)
{
  reveal PrivateSum();
  var filtered := set c | c in candidates && question in c && c[question] :: c;
  var rFiltered := set c' | c' in RelabelCandidateSet(candidates, f) &&
    f[question] in c' && c'[f[question]] :: c';
  assert rFiltered == RelabelCandidateSet(filtered, f) by {
    forall c' | c' in rFiltered ensures c' in RelabelCandidateSet(filtered, f) {
      var c :| c in candidates && c' == RelabelCandidate(c, f);
      var q0 :| q0 in c.Keys && f[q0] == f[question];
      assert q0 == question && c[question] == c'[f[question]];
    }
    forall c' | c' in RelabelCandidateSet(filtered, f) ensures c' in rFiltered {
      var c :| c in filtered && c' == RelabelCandidate(c, f);
      assert f[question] in c' && c'[f[question]] == c[question];
    }
  }
  relabel_multiplicity_sum(filtered, multiplicity, sum, f);
}

lemma relabel_cdpc_semantics<A(!new), B(!new)>(
    fitness:map<Candidate<A>, bool>, multiplicity:map<Candidate<A>, nat>,
    privateQuestions:set<A>, thresholds:CDPCThresholds<real>,
    candidates:set<Candidate<A>>, tree:InterviewModel<A>, f:map<A, B>)
  requires InjectiveMap(f) && fitness.Keys == multiplicity.Keys
  requires privateQuestions <= f.Keys && InterviewQuestions(tree) <= f.Keys
  requires candidates != {} && candidates <= multiplicity.Keys
  requires forall c | c in multiplicity.Keys :: c.Keys <= f.Keys
  requires CDPCInterviewSemantics(fitness, multiplicity, privateQuestions, thresholds, candidates, tree)
  ensures RelabelCandidateSet(candidates, f) != {}
  ensures CDPCInterviewSemantics(
    RelabelCandidateMap(fitness, f), RelabelCandidateMap(multiplicity, f),
    ImageMap_set(privateQuestions, f), thresholds,
    RelabelCandidateSet(candidates, f), RelabelInterview(tree, f))
  decreases tree, 0
{
  reveal CDPCInterviewSemantics(), InterviewQuestions();
  var sample :| sample in candidates;
  assert RelabelCandidate(sample, f) in RelabelCandidateSet(candidates, f);
  match tree
  case End =>
    var totalSum:nat, fitSum:nat :|
      MultiplicitySum(candidates, multiplicity, totalSum) &&
      FitSum(candidates, fitness, multiplicity, fitSum) &&
      ((fitSum as real) <= thresholds.fitnessLower * (totalSum as real) ||
       thresholds.fitnessUpper * (totalSum as real) <= (fitSum as real));
    relabel_multiplicity_sum(candidates, multiplicity, totalSum, f);
    relabel_fit_sum(candidates, fitness, multiplicity, fitSum, f);
    var pTotal:nat :| MultiplicitySum(candidates, multiplicity, pTotal) &&
      (forall q | q in privateQuestions ::
        exists pSum:nat | PrivateSum(candidates, q, multiplicity, pSum) ::
          thresholds.privateLower * (pTotal as real) <= (pSum as real) <= thresholds.privateUpper * (pTotal as real));
    relabel_multiplicity_sum(candidates, multiplicity, pTotal, f);
    forall q' | q' in ImageMap_set(privateQuestions, f)
      ensures exists pSum:nat | PrivateSum(RelabelCandidateSet(candidates, f), q', RelabelCandidateMap(multiplicity, f), pSum) ::
        thresholds.privateLower * (pTotal as real) <= (pSum as real) <= thresholds.privateUpper * (pTotal as real)
    {
      var q :| q in privateQuestions && f[q] == q';
      var pSum:nat :| PrivateSum(candidates, q, multiplicity, pSum) &&
        thresholds.privateLower * (pTotal as real) <= (pSum as real) <= thresholds.privateUpper * (pTotal as real);
      relabel_private_sum(candidates, q, multiplicity, pSum, f);
    }
  case Ask(q, whenTrue, whenFalse) =>
    relabel_cdpc_branch(fitness, multiplicity, privateQuestions, thresholds,
      FilterCandidates(candidates, q, true), whenTrue, f);
    relabel_cdpc_branch(fitness, multiplicity, privateQuestions, thresholds,
      FilterCandidates(candidates, q, false), whenFalse, f);
    relabel_filter_candidates(candidates, q, true, f);
    relabel_filter_candidates(candidates, q, false, f);
}

lemma relabel_cdpc_branch<A(!new), B(!new)>(
    fitness:map<Candidate<A>, bool>, multiplicity:map<Candidate<A>, nat>,
    privateQuestions:set<A>, thresholds:CDPCThresholds<real>,
    candidates:set<Candidate<A>>, tree:InterviewModel<A>, f:map<A, B>)
  requires InjectiveMap(f) && fitness.Keys == multiplicity.Keys
  requires privateQuestions <= f.Keys && InterviewQuestions(tree) <= f.Keys
  requires candidates <= multiplicity.Keys
  requires forall c | c in multiplicity.Keys :: c.Keys <= f.Keys
  requires CDPCBranch(fitness, multiplicity, privateQuestions, thresholds, candidates, tree)
  ensures CDPCBranch(
    RelabelCandidateMap(fitness, f), RelabelCandidateMap(multiplicity, f),
    ImageMap_set(privateQuestions, f), thresholds,
    RelabelCandidateSet(candidates, f), RelabelInterview(tree, f))
  decreases tree, 1
{
  reveal CDPCBranch();
  if candidates == {} {
    assert RelabelCandidateSet(candidates, f) == {};
  } else {
    var sample :| sample in candidates;
    assert RelabelCandidate(sample, f) in RelabelCandidateSet(candidates, f);
    var pTotal:nat :| MultiplicitySum(candidates, multiplicity, pTotal) &&
      (forall q | q in privateQuestions ::
        exists pSum:nat | PrivateSum(candidates, q, multiplicity, pSum) ::
          thresholds.privateLower * (pTotal as real) <= (pSum as real) <= thresholds.privateUpper * (pTotal as real));
    relabel_multiplicity_sum(candidates, multiplicity, pTotal, f);
    forall q' | q' in ImageMap_set(privateQuestions, f)
      ensures exists pSum:nat | PrivateSum(RelabelCandidateSet(candidates, f), q', RelabelCandidateMap(multiplicity, f), pSum) ::
        thresholds.privateLower * (pTotal as real) <= (pSum as real) <= thresholds.privateUpper * (pTotal as real)
    {
      var q :| q in privateQuestions && f[q] == q';
      var pSum:nat :| PrivateSum(candidates, q, multiplicity, pSum) &&
        thresholds.privateLower * (pTotal as real) <= (pSum as real) <= thresholds.privateUpper * (pTotal as real);
      relabel_private_sum(candidates, q, multiplicity, pSum, f);
    }
    relabel_cdpc_semantics(fitness, multiplicity, privateQuestions, thresholds, candidates, tree, f);
  }
}

lemma cdpc_relabel_forward<A(!new), B(!new)>(instance:CDPCModel<A>, f:map<A, B>)
  requires CDPCValidInstance(instance)
  requires instance.questions <= f.Keys && InjectiveMap(f)
  requires CDPC(instance)
  ensures CDPCValidInstance(RelabelCDPCModel(instance, f))
  ensures CDPC(RelabelCDPCModel(instance, f))
{
  cdpc_relabel_valid(instance, f);
  var r := RelabelCDPCModel(instance, f);
  var tree :| CDPCCertificate(instance, tree);
  relabel_interview_fits(tree, instance.questions, f);
  relabel_cdpc_semantics(instance.fitness, instance.multiplicity,
    instance.privateQuestions, instance.thresholds, instance.fitness.Keys, tree, f);
  assert CDPCCertificate(r, RelabelInterview(tree, f));
}

lemma cdpc_relabel_equivalence<A(!new), B(!new)>(instance:CDPCModel<A>, f:map<A, B>)
  requires CDPCValidInstance(instance)
  requires instance.questions <= f.Keys && InjectiveMap(f)
  ensures CDPCValidInstance(RelabelCDPCModel(instance, f))
  ensures CDPC(instance) <==> CDPC(RelabelCDPCModel(instance, f))
{
  cdpc_relabel_inverse(instance, f);
  var r := RelabelCDPCModel(instance, f);
  if CDPC(instance) {
    cdpc_relabel_forward(instance, f);
  }
  if CDPC(r) {
    cdpc_relabel_forward(r, InverseMap(f));
  }
}
