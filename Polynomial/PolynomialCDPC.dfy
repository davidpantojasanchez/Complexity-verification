include "../Foundations/RepresentationBounds.dfy"
include "../Problems/CDPCRepresentation.dfy"
include "../Problems/CDPCLemmas.dfy"
include "../Problems/SetSystemRepresentation.dfy"
include "../Problems/SetCover.dfy"
include "../Collections/Interview.dfy"
include "../Collections/Set.dfy"
include "../Collections/Map.dfy"
include "../Arithmetic/PolynomialBounds.dfy"
include "../Foundations/ExactCollectionSizes.dfy"
include "../Foundations/CollectionLaws.dfy"
include "../Foundations/LoopCosts.dfy"
include "../Arithmetic/CostedArithmetic.dfy"

/*
Formally demonstrates that the function bounds estabilished in the verifications and 
transformations (verification time, transformation time, short certificate size, and
transformation output size) are polynomial, using the generic and reusable IsPolynomial
and HasPolynomialBound predicates.
*/

// Main results

lemma budget_verify_cdpc_is_polynomial()
  ensures HasPolynomialBound((n:nat) => true, (n:nat) => n, BudgetVerifyCDPC, VerifyCDPCBudgetCoefficient, 21)
  ensures IsPolynomial((n:nat) => true, (n:nat) => n, BudgetVerifyCDPC)
{
  polynomial_witness((n:nat) => true, (n:nat) => n, BudgetVerifyCDPC, VerifyCDPCBudgetCoefficient, 21);
}

lemma cdpc_certificate_size_is_polynomial()
  ensures HasPolynomialBound((n:nat) => true, (n:nat) => n, BudgetCDPCCertificateSize, CDPCCertificateSizeCoefficient, 3)
  ensures IsPolynomial((n:nat) => true, (n:nat) => n, BudgetCDPCCertificateSize)
{
  polynomial_witness((n:nat) => true, (n:nat) => n, BudgetCDPCCertificateSize, CDPCCertificateSizeCoefficient, 3);
}

lemma budget_transform_set_cover_to_cdpc_is_polynomial()
  ensures HasPolynomialBound((n:nat) => true, (n:nat) => n, BudgetTransformSetCoverToCDPC, SetCoverToCDPCBudgetCoefficient, 56)
  ensures IsPolynomial((n:nat) => true, (n:nat) => n, BudgetTransformSetCoverToCDPC)
{
  polynomial_witness((n:nat) => true, (n:nat) => n, BudgetTransformSetCoverToCDPC, SetCoverToCDPCBudgetCoefficient, 56);
}

lemma set_cover_to_cdpc_output_size_is_polynomial()
  ensures HasPolynomialBound((n:nat) => true, (n:nat) => n, BudgetSetCoverToCDPCOutputSize, SetCoverToCDPCOutputSizeCoefficient, 20)
  ensures IsPolynomial((n:nat) => true, (n:nat) => n, BudgetSetCoverToCDPCOutputSize)
{
  polynomial_witness((n:nat) => true, (n:nat) => n, BudgetSetCoverToCDPCOutputSize, SetCoverToCDPCOutputSizeCoefficient, 20);
}

// Other results and auxiliary lemmas

// Bounds in canonical sizes

// With a short certificate, the verifier budget is bounded in the instance size alone.
lemma budget_verify_cdpc_short_input_bound<Q(!new)>(instance:CDPCInstance<Q>, interview:Interview<Q>, weight:Q -> nat)
  requires interview.Size(weight) <= BudgetCDPCCertificateSize(instance.Size(weight))
  ensures var instanceSize := instance.Size(weight);
    var input := CDPCInputSize(instance, interview, weight);
    BudgetVerifyCDPC(input) <= VerifyCDPCBudgetCoefficient*NatPower(5, 21)*NatPower(instanceSize+1, 63)
{
  var instanceSize := instance.Size(weight);
  var input := CDPCInputSize(instance, interview, weight);
  weighted_monomial_bound(instanceSize, instanceSize, 1, 3, 1);
  polynomial_size_substitution(instanceSize, input, BudgetVerifyCDPC(input), 4, 3, VerifyCDPCBudgetCoefficient, 21);
}

lemma budget_verify_cdpc_input_bound<Q(!new)>(instance:CDPCInstance<Q>, interview:Interview<Q>, weight:Q -> nat)
  ensures var size := CDPCInputSizeBound(instance, interview, weight);
    NatBits(MultiplicityMaximum(instance.multiplicity.Model())) <= size &&
    BudgetVerifyCDPCPhase(size) <= BudgetVerifyCDPC(CDPCInputSize(instance, interview, weight))
{
  var multiplicity := instance.multiplicity;
  var input := CDPCInputSize(instance, interview, weight);
  var size := CDPCInputSizeBound(instance, interview, weight);
  var model := multiplicity.Model();
  assert NatBits(MultiplicityMaximum(model)) <= multiplicity.SizeBound(weight, BoolBits, NatBits) by {
    if model == map[] {
      assert NatBits(0) == 1 by { reveal NatBits(); }
    } else {
      max_by_properties(model.Values, (value:nat) => value);
      var maximum :| maximum in model.Values && maximum == MultiplicityMaximum(model);
      var candidate :| candidate in model && model[candidate] == maximum;
      representation_member_map_map_t(model, weight, BoolBits, NatBits, candidate);
    }
  }
  cdpc_input_size_bound_polynomial(instance, interview, weight);
  cdpc_budget_polynomial(size);
  polynomial_size_substitution(input, size, BudgetVerifyCDPCPhase(size), 32, 3, 12000, 7);
}

lemma cdpc_certificate_instance_size_bound<Q(!new)>(instance:CDPCInstance<Q>, certificate:Interview<Q>, weight:Q -> nat)
  requires InterviewFits(certificate.Model(), instance.questions.Model())
  requires certificate.NodeCount() <= CDPCCertificateNodeCountBound(instance.fitness.Cardinality()+instance.questions.Cardinality()+1)
  ensures certificate.Size(weight) <= BudgetCDPCCertificateSize(instance.Size(weight))
{
  var n := instance.Size(weight);
  var questions := instance.questions.Model();
  var structural := instance.fitness.Cardinality()+instance.questions.Cardinality()+1;
  var nodes := certificate.NodeCount();
  var bits := MaxBy(questions, weight);
  cdpc_short_node_count_bound(n, structural, nodes);
  // Fitting interviews use only labels already present in the instance.
  interview_questions_bound(certificate.Model(), questions);
  max_by_properties(questions, weight);
  interview_size_bound(certificate.Model(), weight, bits);
  polynomial_product_bound(n, nodes, 1+bits, 3, 1, 2, 1);
}

lemma budget_transform_set_cover_to_cdpc_input_bound<T(!new)>(instance:SetSystemInstance<T>, weight:T -> nat)
  requires instance.universe.Init() && instance.sets.Init()
  ensures BudgetTransformSetCoverToCDPCPhase(instance.universe.Cardinality()+instance.sets.Cardinality()+1,
    CDPCConstructionLeafBound(instance.universe, instance.sets, instance.k, weight)) <=
      BudgetTransformSetCoverToCDPC(instance.Size(weight))
{
  var U, S, k := instance.universe, instance.sets, instance.k;
  var input := instance.Size(weight);
  var n := U.Cardinality()+S.Cardinality()+1;
  var bits := CDPCConstructionLeafBound(U, S, k, weight);
  cdpc_construction_scale_polynomial(instance, weight);
  cdpc_construction_budget_polynomial(n, bits);
  polynomial_size_substitution(input, n+bits, BudgetTransformSetCoverToCDPCPhase(n, bits), 12, 4, 2000000, 14);
}

lemma cdpc_construction_output_input_bound<T(!new)>(
    instance:SetSystemInstance<T>, r:CDPCSetInstance<T>, weight:T -> nat, n:nat, bits:nat)
  requires instance.universe.Init() && instance.sets.Init()
  requires n == instance.universe.Cardinality()+instance.sets.Cardinality()+1
  requires bits == CDPCConstructionLeafBound(instance.universe, instance.sets, instance.k, weight)
  requires r.questions.SizeBound(weight) <= CDPCConstructionSizeBound(n, bits)
  requires r.privateQuestions.SizeBound(weight) <= CDPCConstructionSizeBound(n, bits)
  requires r.fitness.SizeBound(weight, BoolBits, BoolBits) <= CDPCConstructionSizeBound(n, bits)
  requires r.multiplicity.SizeBound(weight, BoolBits, NatBits) <= CDPCConstructionSizeBound(n, bits)
  requires CDPCThresholdsBits(r.thresholds) <= 8*bits
  ensures r.Size(weight) <= BudgetSetCoverToCDPCOutputSize(instance.Size(weight))
{
  var m := n+bits;
  cdpc_construction_size_bound_polynomial(n, bits);
  polynomial_degree_weaken(m, 5+8*bits, 13, 1, 4);
  polynomial_degree_weaken(m, r.Size(weight), 45, 4, 5);
  cdpc_construction_scale_polynomial(instance, weight);
  polynomial_size_substitution(instance.Size(weight), m, r.Size(weight), 12, 4, 64, 5);
}


// Internal phase and representation bounds

lemma {:isolate_assertions} cdpc_input_size_bound_polynomial<Q(!new)>(instance:CDPCInstance<Q>, interview:Interview<Q>, weight:Q -> nat)
  ensures var input := CDPCInputSize(instance, interview, weight);
    input <= CDPCInputSizeBound(instance, interview, weight) <=
      32*NatPower(input+1, 3)
{
  var questions, fitness, multiplicity, privateQuestions, thresholds :=
    instance.questions, instance.fitness, instance.multiplicity, instance.privateQuestions, instance.thresholds;
  var input := CDPCInputSize(instance, interview, weight);
  weighted_monomial_bound(questions.Size(weight)+1, input, 2, 3, 4);
  weighted_monomial_bound(privateQuestions.Size(weight)+1, input, 2, 3, 4);
  weighted_monomial_bound(fitness.Size(weight, BoolBits, BoolBits)+1, input, 3, 3, 7);
  weighted_monomial_bound(multiplicity.Size(weight, BoolBits, NatBits)+1, input, 3, 3, 7);
  weighted_monomial_bound(interview.Size(weight)+1, input, 2, 3, 2);
  weighted_monomial_bound(5+CDPCThresholdsBits(thresholds), input, 1, 3, 1);
  var cube := NatPower(input+1, 3);
  assert questions.SizeBound(weight) <= 4*cube && privateQuestions.SizeBound(weight) <= 4*cube;
  assert fitness.SizeBound(weight, BoolBits, BoolBits) <= 7*cube && multiplicity.SizeBound(weight, BoolBits, NatBits) <= 7*cube;
  assert interview.SizeBound(weight) <= 2*cube && 5+CDPCThresholdsBits(thresholds) <= cube;
  reveal CDPCInputSizeBound(), instance.SizeBound();
}

lemma {:isolate_assertions} cdpc_budget_polynomial(n:nat)
  ensures BudgetVerifyCDPCPhase(n) <= 12000*NatPower(n+1, 7)
{
  reveal BudgetVerifyCDPCPhase();
  cdpc_helper_budget_polynomial(n);
  polynomial_product_bound(n, n, n, 1, 1, 1, 1);
  multiplication_associative(2, n, n);
  nat_multiplication_monotonic(2, n*n, NatPower(n+1, 2));
  monomial_bound(0, n, 0, 2);
  assert 2*n*n+1 <= 3*NatPower(n+1, 2);
  assert 2*n*n+2 <= 4*NatPower(n+1, 2);
  polynomial_product_bound(n, 2*n*n+2, 3*BudgetPrimitiveStep(n), 4, 66, 2, 3);
  polynomial_product_bound(n, 2*n*n+1, 6*BudgetPrimitiveStep(n), 3, 132, 2, 3);
  polynomial_product_bound(n, 2*(2*n*n+1), BudgetCDPCNode(n), 6, 1682, 2, 5);
  var scan := (2*n*n+2)*(3*BudgetPrimitiveStep(n));
  var fits := (2*n*n+1)*(6*BudgetPrimitiveStep(n));
  var tree := (2*(2*n*n+1))*BudgetCDPCNode(n);
  polynomial_sum_bound(n,2*BudgetPrimitiveStep(n),scan,44,264,3,5,5);
  polynomial_sum_bound(n,2*BudgetPrimitiveStep(n)+scan,382*NatPower(n+1,5),308,382,5,5,5);
  polynomial_sum_bound(n,2*BudgetPrimitiveStep(n)+scan+382*NatPower(n+1,5),fits,690,396,5,5,5);
  polynomial_sum_bound(n,2*BudgetPrimitiveStep(n)+scan+382*NatPower(n+1,5)+fits,tree,1086,10092,5,7,7);
}

// Fixed polynomial bounds for the helper phase, independent of the input.
lemma {:isolate_assertions} cdpc_helper_budget_polynomial(n:nat)
  ensures BudgetPrimitiveStep(n) <= 22*NatPower(n+1, 3)
  ensures BudgetCDPCSum(n) <= 220*NatPower(n+1, 4)
  ensures BudgetCDPCFilter(n) <= 198*NatPower(n+1, 4)
  ensures BudgetCDPCClassification(n) <= 544*NatPower(n+1, 4)
  ensures BudgetCDPCPrivateQuestion(n) <= 324*NatPower(n+1, 4)
  ensures BudgetCDPCPrivacy(n) <= 632*NatPower(n+1, 5)
  ensures BudgetCDPCNode(n) <= 1682*NatPower(n+1, 5)
{
  reveal BudgetCDPCSum(), BudgetCDPCFilter(),
    BudgetCDPCClassification(), BudgetCDPCPrivateQuestion(), BudgetCDPCPrivacy(), BudgetCDPCNode();
  budget_primitive_step_polynomial(n);
  polynomial_product_bound(n, n, 7*BudgetPrimitiveStep(n), 1, 154, 1, 3);
  polynomial_product_bound(n, n, 6*BudgetPrimitiveStep(n), 1, 132, 1, 3);
  polynomial_sum_bound(n,3*BudgetPrimitiveStep(n),n*(7*BudgetPrimitiveStep(n)),66,154,3,4,4);
  polynomial_sum_bound(n,3*BudgetPrimitiveStep(n),n*(6*BudgetPrimitiveStep(n)),66,132,3,4,4);
  polynomial_product_bound(n, 2*n+1, n, 2, 1, 1, 1);
  multiplication_associative(2, 2*n+1, n);
  nat_multiplication_monotonic(2, (2*n+1)*n, 2*NatPower(n+1, 2));
  polynomial_degree_weaken(n, 4+4*(3*n+1), 12, 1, 2);
  polynomial_degree_weaken(n, 4 + 2*(2*n+1)*n + 4*(3*n+1), 26, 2, 3);
  assert BudgetCDPCComparisonArithmetic(n) <= 26*NatPower(n+1, 3);
  polynomial_sum_bound(n,2*BudgetCDPCSum(n),2*BudgetCDPCComparisonArithmetic(n),440,52,4,3,4);
  polynomial_sum_bound(n,BudgetCDPCSum(n),2*BudgetCDPCComparisonArithmetic(n),220,52,4,3,4);
  polynomial_sum_bound(n,BudgetCDPCPrivateQuestion(n),3*BudgetPrimitiveStep(n),324,66,4,3,4);
  polynomial_product_bound(n, n, BudgetCDPCPrivateQuestion(n)+3*BudgetPrimitiveStep(n), 1, 390, 1, 4);
  polynomial_sum_bound(n,BudgetCDPCSum(n),BudgetPrimitiveStep(n),220,22,4,3,4);
  polynomial_sum_bound(n,BudgetCDPCSum(n)+BudgetPrimitiveStep(n),n*(BudgetCDPCPrivateQuestion(n)+3*BudgetPrimitiveStep(n)),242,390,4,5,5);
  polynomial_sum_bound(n,5*BudgetPrimitiveStep(n),2*BudgetCDPCFilter(n)+BudgetCDPCClassification(n),110,940,3,4,4);
  polynomial_sum_bound(n,5*BudgetPrimitiveStep(n)+2*BudgetCDPCFilter(n)+BudgetCDPCClassification(n),BudgetCDPCPrivacy(n),1050,632,4,5,5);
}

lemma cdpc_short_node_count_bound(n:nat, structural:nat, nodes:nat)
  requires structural <= n && nodes <= 2*structural*structural+1
  ensures n+nodes <= 3*NatPower(n+1, 2)
{
  polynomial_product_bound(n, structural, structural, 1, 1, 1, 1);
  multiplication_associative(2, structural, structural);
  nat_multiplication_monotonic(2, structural*structural, NatPower(n+1, 2));
  polynomial_degree_weaken(n, n+1, 1, 1, 2);
}

// Initialization identifies the ghost universes used by the construction leaf bound
// with actual input contents. No value bound on k or integer labels is assumed.
lemma cdpc_construction_scale_polynomial<T(!new)>(instance:SetSystemInstance<T>, weight:T -> nat)
  requires instance.universe.Init() && instance.sets.Init()
  ensures var n := instance.universe.Cardinality()+instance.sets.Cardinality()+1;
    var input := instance.Size(weight);
    n+CDPCConstructionLeafBound(instance.universe, instance.sets, instance.k, weight) <= 12*NatPower(input+1, 4)
{
  var U, S := instance.universe, instance.sets;
  var input := instance.Size(weight);
  var n := U.Cardinality()+S.Cardinality()+1;
  cdpc_construction_value_polynomial_bound(n);
  nat_bits_linear_bound(CDPCConstructionValueBound(n));
  polynomial_base_monotonic(n+1, input+1, 4);
  polynomial_degree_weaken(input, 2*input+1, 3, 1, 4);
  reveal CDPCConstructionLeafBound();
}

lemma cdpc_construction_value_polynomial_bound(n:nat)
  ensures CDPCConstructionValueBound(n) <= 8*NatPower(n+1, 4)
{
  assert {:fuel NatPower, 5} CDPCConstructionValueBound(n) ==
    4*NatPower(n, 4)+2*NatPower(n, 3)+NatPower(n, 1)+1;
  weighted_monomial_bound(n, n, 4, 4, 4);
  weighted_monomial_bound(n, n, 3, 4, 2);
  weighted_monomial_bound(n, n, 1, 4, 1);
  weighted_monomial_bound(n, n, 0, 4, 1);
}

// Keep the construction dimensions and leaf widths independent; combine them
// only for the scalar polynomial envelope, without changing primitive prices.
lemma cdpc_construction_budget_polynomial(n:nat, bits:nat)
  requires NatBits(CDPCConstructionValueBound(n)) <= bits
  ensures BudgetTransformSetCoverToCDPCPhase(n,bits) <= 2000000*NatPower(n+bits+1, 14)
{
  var m := n+bits;
  var primitiveBudget := BudgetCDPCConstructionPrimitive(n, bits);
  cdpc_construction_primitive_polynomial(n, bits);
  reveal BudgetNontrivialCase(), BudgetCandidateStep();
  polynomial_product_bound(m, n, BudgetQuestionStep(n,bits), 1, 100000, 1, 12);
  polynomial_sum_bound(m, 12*primitiveBudget, n*BudgetQuestionStep(n,bits), 240000, 100000, 12, 13, 13);
  polynomial_product_bound(m, n, BudgetCandidateStep(n,bits), 1, 340000, 1, 13);
  polynomial_product_bound(m, 23+11*n, primitiveBudget, 34, 20000, 1, 12);
  polynomial_sum_bound(m, (23+11*n)*primitiveBudget, n*BudgetCandidateStep(n,bits), 680000, 340000, 13, 14, 14);
  polynomial_sum_bound(m, 14*primitiveBudget, BudgetNontrivialCase(n,bits), 280000, 1020000, 12, 14, 14);
}

lemma cdpc_construction_size_bound_polynomial(n:nat, bits:nat)
  ensures CDPCConstructionSizeBound(n, bits) <= 8*NatPower(n+bits+1, 4)
{
  var m := n+bits;
  reveal CDPCConstructionSizeBound();
  polynomial_product_bound(m, n+1, n+1, 1, 1, 1, 1);
  polynomial_product_bound(m, n+1, 1+(n+1)*(1+n), 1, 2, 1, 2);
  assert CDPCConstructionVolumeBound(n) <= 2*NatPower(m+1, 3);
  representation_size_bound_polynomial(CDPCConstructionVolumeBound(n), MapEntryWidth(bits+1), m, 2, 3, 3);
  polynomial_degree_weaken(m, bits, 1, 1, 4);
}

lemma cdpc_construction_primitive_polynomial(n:nat, bits:nat)
  requires NatBits(CDPCConstructionValueBound(n)) <= bits
  ensures BudgetCDPCConstructionPrimitive(n, bits) <= 20000*NatPower(n+bits+1, 12)
{
  var m := n+bits;
  reveal BudgetCDPCConstructionPrimitive();
  cdpc_construction_size_bound_polynomial(n, bits);
  var size := CDPCConstructionSizeBound(n, bits);
  var representation := CostRepresentation(2*size+1, size, size);
  cost_representation_polynomial(2*size+1, size, size, size, 3, 1);
  polynomial_size_substitution(m, size, representation, 8, 4, 12, 3);
  assert {:fuel NatPower, 4} NatPower(9, 3) == 729;
  assert representation <= 8748*NatPower(m+1, 12);
  var valueBits := NatBits(CDPCConstructionValueBound(n));
  nonnegative_product_monotonic(valueBits, valueBits, m, m);
  polynomial_product_bound(m, m, m, 1, 1, 1, 1);
  polynomial_degree_weaken(m, 1+2*m, 3, 1, 2);
  var arithmetic := BudgetNatArithmetic(CDPCConstructionValueBound(n));
  polynomial_sum_bound(m, representation, arithmetic, 8748, 4, 12, 2, 12);
  polynomial_sum_bound(m, representation+arithmetic, 2*bits+1, 8752, 3, 12, 1, 12);
  assert BudgetCDPCConstructionPrimitive(n, bits) == representation+arithmetic+(2*bits+1);
  nat_multiplication_monotonic(NatPower(m+1, 12), 8755, 20000);
}

lemma multiplicity_maximum_bound<Q(!new)>(multiplicity:map<Candidate<Q>, nat>)
  ensures forall candidate | candidate in multiplicity :: multiplicity[candidate] <= MultiplicityMaximum(multiplicity)
{
  forall candidate | candidate in multiplicity
    ensures multiplicity[candidate] <= MultiplicityMaximum(multiplicity)
  {
    max_by_member(multiplicity.Values, multiplicity[candidate], (value:nat) => value);
  }
}

// Separate scalar composition from the valid-instance quantifiers.
lemma {:isolate_assertions} cdpc_admissibility_counter_bound(population:nat, questions:nat, n:nat, countedNodes:nat,
    base:nat, beforeCount:nat, afterCount:nat, counter:nat)
  requires population <= n && questions <= n
  requires base <= 2*BudgetPrimitiveStep(n)
  requires countedNodes <= 2*population*questions+2
  requires beforeCount <= base+CostMultiplyNat(2, population)+CostMultiplyNat(2*population, questions)+
    CostAddNat(2*population*questions, 1)
  requires afterCount <= beforeCount+countedNodes*BudgetCountInterviewNode(2*population*questions+2, n)
  requires counter <= afterCount+CostLessEqualNat(countedNodes, 2*population*questions+1)
  ensures 2*population*questions+1 <= 2*n*n+1
  ensures counter <= 2*BudgetPrimitiveStep(n)+(2*n*n+2)*(3*BudgetPrimitiveStep(n))+382*NatPower(n+1, 5)
{
  var limit := 2*population*questions+1;
  nat_bits_monotonic(countedNodes, limit+1);
  nat_multiplication_monotonic(BudgetCountInterviewNode(limit+1, n), countedNodes, limit+1);
  var primitiveBudget := BudgetPrimitiveStep(n);
  assert counter <= 2*primitiveBudget+BudgetCDPCAdmissibility(population, questions, n);
  assert BudgetCDPCAdmissibility(population, questions, n) ==
    (limit+1)*(3*primitiveBudget)+BudgetCDPCAdmissibilityArithmetic(population, questions) by {
    reveal BudgetCountInterviewNode(), BudgetCDPCAdmissibilityArithmetic();
  }
  nonnegative_product_monotonic(population, questions, n, n);
  nat_multiplication_monotonic(3*primitiveBudget, limit+1, 2*n*n+2);
  budget_cdpc_admissibility_arithmetic_polynomial(population, questions, n);
}

lemma budget_cdpc_tree_bound(nodes:nat, limit:nat, n:nat)
  requires nodes <= limit
  ensures BudgetCDPCTree(nodes, n) <= (2*limit)*BudgetCDPCNode(n)
{
  if nodes > 0 {
    nonnegative_product_monotonic(2*nodes-1, BudgetCDPCNode(n), 2*limit, BudgetCDPCNode(n));
  }
}

// Tree-cost arithmetic for recursive proofs, independent of quantified population facts.

lemma tree_budget_combine(
    nodes:nat, trueNodes:nat, falseNodes:nat, nodeBudget:nat, branchFactor:nat,
    counterBase:nat, setupCounter:nat, afterTrueCounter:nat, counter:nat)
  requires afterTrueCounter <= setupCounter + branchFactor * trueNodes * nodeBudget
  requires nodes == 1 + trueNodes + falseNodes
  requires setupCounter <= counterBase + nodeBudget
  requires counter <= afterTrueCounter + branchFactor * falseNodes * nodeBudget
  ensures counter <= counterBase + (branchFactor * (nodes - 1) + 1) * nodeBudget
  ensures branchFactor == 1 ==> counter <= counterBase + nodes*nodeBudget
  ensures branchFactor == 2 ==> counter <= counterBase + (2*nodes-1)*nodeBudget
{}

// Shared numeric invariant for all three sums; no collection or cost context is
// needed to prove the growth of a partial population and its representation.
lemma cdpc_sum_bits_from_count(sum:nat, count:nat, maximum:nat)
  requires sum <= count*maximum
  ensures NatBits(sum) <= NatBits(count)+NatBits(maximum)
{
  nat_bits_multiply(count, maximum);
  nat_bits_monotonic(sum, count*maximum);
}

lemma cdpc_sum_step_bound(sum:nat, previous:nat, processed:nat, count:nat, maximum:nat)
  requires processed < count
  requires previous <= LinearLoopBudget(0, maximum, processed) && sum <= previous+maximum
  ensures sum <= LinearLoopBudget(0, maximum, processed+1)
  ensures NatBits(sum) <= NatBits(count)+NatBits(maximum)
{
  linear_loop_budget_step(0, maximum, processed);
  linear_loop_budget_bound(0, maximum, processed+1, count);
  cdpc_sum_bits_from_count(sum, count, maximum);
}

lemma {:isolate_assertions} budget_cdpc_admissibility_arithmetic_polynomial(population:nat, questions:nat, n:nat)
  requires population <= n && questions <= n
  ensures BudgetCDPCAdmissibilityArithmetic(population, questions) <= 382*NatPower(n+1, 5)
{
  var limit := 2*population*questions+1;
  assert BudgetCDPCAdmissibilityArithmetic(population, questions) <= 382*NatPower(n+1, 4) by {
    reveal BudgetCDPCAdmissibilityArithmetic();
    polynomial_product_bound(n, population, questions, 1, 1, 1, 1);
    var square := NatPower(n+1, 2);
    assert 1 <= square;
    assert limit <= 2*square+1;
    nat_bits_linear_bound(population);
    nat_bits_linear_bound(2*population);
    nat_bits_linear_bound(questions);
    nat_bits_linear_bound(2*population*questions);
    nat_bits_linear_bound(limit);
    nat_bits_linear_bound(limit+1);
    assert NatBits(2) == 2 && NatBits(1) == 1 by { reveal NatBits(); }
    polynomial_product_bound(n, NatBits(2*population), NatBits(questions), 2, 1, 1, 1);
    assert CostMultiplyNat(2, population) <= 3*NatPower(n+1, 1);
    polynomial_degree_weaken(n, CostMultiplyNat(2, population), 3, 1, 2);
    assert CostMultiplyNat(2*population, questions) <= 3*square;
    assert CostAddNat(2*population*questions, 1) <= 7*square;
    assert CostMultiplyNat(2, population)+CostMultiplyNat(2*population, questions)+CostAddNat(2*population*questions, 1) <= 16*square;
    assert NatBits(limit+1) <= 5*square;
    assert BudgetCountInterviewArithmetic(limit+1) <= 89*square;
    assert limit+1 <= 4*square;
    polynomial_product_bound(n, limit+1, BudgetCountInterviewArithmetic(limit+1), 4, 89, 2, 2);
    assert NatBits(limit) <= 4*square;
    assert CostLessEqualNat(limit+1, limit) <= 10*square;
    polynomial_degree_weaken(n, CostMultiplyNat(2, population)+CostMultiplyNat(2*population, questions)+CostAddNat(2*population*questions, 1), 16, 2, 4);
    polynomial_degree_weaken(n, CostLessEqualNat(limit+1, limit), 10, 2, 4);
    assert BudgetCDPCAdmissibilityArithmetic(population, questions) <= 382*NatPower(n+1, 4);
  }
  polynomial_degree_weaken(n, BudgetCDPCAdmissibilityArithmetic(population, questions), 382, 4, 5);
}

// Bound intermediate values, growing representations and primitive charges.
lemma cdpc_construction_bounds(n:nat, bits:nat)
  requires 1 <= n && 1 <= bits
  ensures NatBits(0) == 1 && NatBits(1) == 1
  ensures 2*n <= CDPCConstructionValueBound(n)
  ensures 2*n*n <= CDPCConstructionValueBound(n)
  ensures n*(2*n*n) <= CDPCConstructionValueBound(n)
  ensures n <= CDPCConstructionVolumeBound(n)
  ensures n*(1+n) <= CDPCConstructionVolumeBound(n)
  ensures n*(1+n*(1+n)) <= CDPCConstructionVolumeBound(n)
  ensures forall volume:nat, width:nat | volume <= CDPCConstructionVolumeBound(n) && 1 <= width <= MapEntryWidth(bits) ::
    RepresentationSizeBound(volume, width) <= CDPCConstructionSizeBound(n, bits)-bits
  ensures forall work:nat, size:nat, operand:nat |
    work <= 2*CDPCConstructionSizeBound(n, bits)+1 &&
    size <= CDPCConstructionSizeBound(n, bits) && operand <= CDPCConstructionSizeBound(n, bits) ::
    CostRepresentation(work, size, operand) <= BudgetCDPCConstructionPrimitive(n, bits)
{
  reveal CDPCConstructionSizeBound();
  assert NatBits(0) == 1 && NatBits(1) == 1 by { reveal NatBits(); }
  nonnegative_product_monotonic(n, 1+n, n+1, 1+n);
  nonnegative_product_monotonic(n, 1+n*(1+n), n+1, 1+(n+1)*(1+n));
  nonnegative_product_monotonic(2, n, 2*n, n);
  nonnegative_product_monotonic(1, 2*n*n, n, 2*n*n);
  var volumeBound := CDPCConstructionVolumeBound(n);
  forall volume:nat, width:nat | volume <= volumeBound && 1 <= width <= MapEntryWidth(bits)
    ensures RepresentationSizeBound(volume, width) <= CDPCConstructionSizeBound(n, bits)-bits
  { representation_size_bound_monotonic(volume, width, volumeBound, MapEntryWidth(bits+1)); }
  var size := CDPCConstructionSizeBound(n, bits);
  cost_representation_uniform_bound(2*size+1, size, size);
}

lemma cdpc_construction_multiplicity_bound(previous:nat, omega:nat, processed:nat, n:nat)
  requires processed < n && omega <= 2*n*n
  requires previous <= processed*omega
  ensures previous+omega <= (processed+1)*omega
  ensures previous+omega <= CDPCConstructionValueBound(n)
  ensures omega <= CDPCConstructionValueBound(n)
{
  nonnegative_product_monotonic(processed+1, omega, n, 2*n*n);
}

// Public budgets in canonical sizes

ghost function BudgetVerifyCDPC(n:nat):nat
{ VerifyCDPCBudgetCoefficient*NatPower(n+1, 21) }

ghost function BudgetCDPCCertificateSize(n:nat):nat
{ CDPCCertificateSizeCoefficient*NatPower(n+1, 3) }

ghost function BudgetTransformSetCoverToCDPC(n:nat):nat
{ SetCoverToCDPCBudgetCoefficient*NatPower(n+1, 56) }

ghost function BudgetSetCoverToCDPCOutputSize(n:nat):nat
{ SetCoverToCDPCOutputSizeCoefficient*NatPower(n+1, 20) }

// Phase budgets and supporting measures

ghost function {:opaque} BudgetVerifyCDPCPhase(n:nat):(budget:nat)
  ensures 2*BudgetPrimitiveStep(n)+(2*n*n+2)*(3*BudgetPrimitiveStep(n))+382*NatPower(n+1, 5) <= budget
  ensures 2*BudgetPrimitiveStep(n)+(2*n*n+2)*(3*BudgetPrimitiveStep(n))+382*NatPower(n+1, 5)+
    (2*n*n+1)*(6*BudgetPrimitiveStep(n)) <= budget
  ensures 2*BudgetPrimitiveStep(n)+(2*n*n+2)*(3*BudgetPrimitiveStep(n))+382*NatPower(n+1, 5)+
    (2*n*n+1)*(6*BudgetPrimitiveStep(n))+(2*(2*n*n+1))*BudgetCDPCNode(n) <= budget
{
  var limit:nat := 2*n*n+1;
  2*BudgetPrimitiveStep(n)+(limit+1)*(3*BudgetPrimitiveStep(n))+382*NatPower(n+1, 5)+
  limit*(6*BudgetPrimitiveStep(n))+(2*limit)*BudgetCDPCNode(n)
}

ghost function {:opaque} BudgetCDPCNode(n:nat):(budget:nat)
  ensures 5*BudgetPrimitiveStep(n)+2*BudgetCDPCFilter(n)+BudgetCDPCClassification(n)+BudgetCDPCPrivacy(n) <= budget
{ 5*BudgetPrimitiveStep(n)+2*BudgetCDPCFilter(n)+BudgetCDPCClassification(n)+BudgetCDPCPrivacy(n) }

ghost function {:opaque} BudgetCDPCFilter(n:nat):(budget:nat)
  ensures 3*BudgetPrimitiveStep(n)+n*(6*BudgetPrimitiveStep(n)) <= budget
{ 3*BudgetPrimitiveStep(n)+n*(6*BudgetPrimitiveStep(n)) }

ghost function {:opaque} BudgetCDPCClassification(n:nat):(budget:nat)
  ensures 2*BudgetCDPCSum(n)+2*BudgetCDPCComparisonArithmetic(n) <= budget
{ 2*BudgetCDPCSum(n)+2*BudgetCDPCComparisonArithmetic(n) }

ghost function {:opaque} BudgetCDPCSum(n:nat):(budget:nat)
  ensures 3*BudgetPrimitiveStep(n)+n*(7*BudgetPrimitiveStep(n)) <= budget
{ 3*BudgetPrimitiveStep(n)+n*(7*BudgetPrimitiveStep(n)) }

// Rational comparison includes cross-products and comparisons at their actual
// operand lengths. n bounds both stored thresholds and population lengths.
ghost function BudgetCDPCComparisonArithmetic(n:nat):nat
{ 4 + 2*(2*n+1)*n + 4*(3*n+1) }

ghost function {:opaque} BudgetCDPCPrivacy(n:nat):(budget:nat)
  ensures BudgetCDPCSum(n)+BudgetPrimitiveStep(n)+n*(BudgetCDPCPrivateQuestion(n)+3*BudgetPrimitiveStep(n)) <= budget
{ BudgetCDPCSum(n)+BudgetPrimitiveStep(n)+n*(BudgetCDPCPrivateQuestion(n)+3*BudgetPrimitiveStep(n)) }

ghost function {:opaque} BudgetCDPCPrivateQuestion(n:nat):(budget:nat)
  ensures BudgetCDPCSum(n)+2*BudgetCDPCComparisonArithmetic(n) <= budget
{ BudgetCDPCSum(n)+2*BudgetCDPCComparisonArithmetic(n) }

// The maximum is ghost: neither computing it nor measuring lengths adds an
// executable scan. Native real thresholds have no bit-cost interpretation.
ghost function MultiplicityMaximum<Q(!new)>(multiplicity:map<Candidate<Q>, nat>):nat
{ MaxBy(multiplicity.Values, (value:nat) => value) }

// Node count includes End leaves and counts both child positions, even when equal.
// This structural bound does not bound the stored bit lengths of question labels.
ghost function CDPCCertificateNodeCountBound(n:nat):nat
{ 2*n*n + 1 }

ghost function BudgetTransformSetCoverToCDPCPhase(n:nat, bits:nat):nat
{ 14*BudgetCDPCConstructionPrimitive(n, bits)+BudgetNontrivialCase(n, bits) }

ghost function {:opaque} BudgetCDPCConstructionPrimitive(n:nat, bits:nat):(budget:nat)
  ensures CostRepresentation(2*CDPCConstructionSizeBound(n, bits)+1,
    CDPCConstructionSizeBound(n, bits), CDPCConstructionSizeBound(n, bits)) <= budget
  ensures CostNew_SetFamily() <= budget
  ensures CostNew_MapFamily() <= budget
  ensures BudgetNatArithmetic(CDPCConstructionValueBound(n)) <= budget
  ensures 2*bits+1 <= budget
{
  var size := CDPCConstructionSizeBound(n,bits);
  cost_representation_monotonic(1,1,0,2*size+1,size,size);
  CostRepresentation(2*size+1,size,size)+
    BudgetNatArithmetic(CDPCConstructionValueBound(n))+2*bits+1
}

// Bounds receiver sizes and the total external operand size of each operation.
// The extra bits cover the value inserted alongside a compound key.
ghost function {:opaque} CDPCConstructionSizeBound(n:nat, bits:nat):(size:nat)
  ensures bits+1 <= size
{ RepresentationSizeBound(CDPCConstructionVolumeBound(n), MapEntryWidth(bits+1))+bits }

ghost function CDPCConstructionVolumeBound(n:nat):nat
{ (n+1)*(1+(n+1)*(1+n)) }

// Bounds all constructed numbers; lengths, not these values, enter arithmetic costs.
ghost function CDPCConstructionValueBound(n:nat):nat
{ n*(2*n*n) + (2*n*n)*(2*n*n) + n + 1 }

ghost function {:opaque} BudgetNontrivialCase(n:nat, bits:nat):(budget:nat)
  ensures 23*BudgetCDPCConstructionPrimitive(n, bits)+
    n*BudgetCandidateStep(n, bits)+n*BudgetSetCandidateStep(n, bits)+n*BudgetQuestionStep(n, bits) <= budget
{
  multiplication_associative(n, 11, BudgetCDPCConstructionPrimitive(n, bits));
  multiplication_associative(n, 6, BudgetCDPCConstructionPrimitive(n, bits));
  multiplication_associative(n, 5, BudgetCDPCConstructionPrimitive(n, bits));
  (23+11*n)*BudgetCDPCConstructionPrimitive(n, bits)+n*BudgetCandidateStep(n, bits)
}

ghost function {:opaque} BudgetCandidateStep(n:nat, bits:nat):(budget:nat)
  ensures 12*BudgetCDPCConstructionPrimitive(n, bits)+n*BudgetQuestionStep(n, bits) <= budget
{ 12*BudgetCDPCConstructionPrimitive(n, bits)+n*BudgetQuestionStep(n, bits) }

ghost function BudgetSetCandidateStep(n:nat, bits:nat):nat
{ 6*BudgetCDPCConstructionPrimitive(n, bits) }

ghost function BudgetQuestionStep(n:nat, bits:nat):nat
{ 5*BudgetCDPCConstructionPrimitive(n, bits) }

ghost function {:opaque} CDPCConstructionLeafBound<T(!new)>(U:Set<T>, S:SetSet<T>, k:nat, weight:T -> nat):(bits:nat)
  ensures U.ULeafBits(weight) <= bits && S.ULeafBits(weight) <= bits
  ensures NatBits(k) <= bits
  ensures NatBits(CDPCConstructionValueBound(U.Cardinality()+S.Cardinality()+1)) <= bits
{
  U.ULeafBits(weight)+S.ULeafBits(weight)+NatBits(k)+
  NatBits(CDPCConstructionValueBound(U.Cardinality()+S.Cardinality()+1))
}

// Three tree accesses and a conservative budget for local scalar arithmetic.
ghost function {:opaque} BudgetCountInterviewNode(bound:nat, n:nat):(budget:nat)
  ensures BudgetCountInterviewArithmetic(bound)+3*BudgetPrimitiveStep(n) <= budget
{ 3*BudgetPrimitiveStep(n)+BudgetCountInterviewArithmetic(bound) }

ghost function BudgetCountInterviewArithmetic(bound:nat):nat
{ 1 + 8*(1+2*NatBits(bound)) }

ghost function BudgetCDPCAdmissibility(population:nat, questions:nat, n:nat):nat
{
  var limit := 2*population*questions+1;
  CostMultiplyNat(2, population)+CostMultiplyNat(2*population, questions)+
  CostAddNat(2*population*questions, 1)+
  (limit+1)*BudgetCountInterviewNode(limit+1, n)+CostLessEqualNat(limit+1, limit)
}

ghost function {:opaque} BudgetCDPCAdmissibilityArithmetic(population:nat, questions:nat):nat
{
  var limit := 2*population*questions+1;
  CostMultiplyNat(2, population) + CostMultiplyNat(2*population, questions) +
  CostAddNat(2*population*questions, 1) +
  (limit+1)*BudgetCountInterviewArithmetic(limit+1) + CostLessEqualNat(limit+1, limit)
}

// One core check per node and one branch check per nonroot node.
// The zero case keeps the scalar budget total on nat.
ghost function BudgetCDPCTree(nodes:nat, n:nat):nat
{
  if nodes == 0 then 0 else
    nat_multiplication_monotonic(2*nodes-1, 0, BudgetCDPCNode(n));
    (2*nodes-1)*BudgetCDPCNode(n)
}

ghost function BudgetPrepareSourceSets(n:nat, bits:nat):nat
{ 3*BudgetCDPCConstructionPrimitive(n, bits) }

ghost function BudgetBuildQuestionSets(n:nat, bits:nat):nat
{ 3*BudgetCDPCConstructionPrimitive(n, bits) }

ghost function BudgetHandlePositiveCase(n:nat, bits:nat):nat
{ 10*BudgetCDPCConstructionPrimitive(n, bits) }

// Constants

// Fixed cost envelope in canonical verifier input size, including the candidate.
ghost const VerifyCDPCBudgetCoefficient:nat := 12000*NatPower(33, 7)

// Fixed cost envelope in canonical source instance size.
ghost const SetCoverToCDPCBudgetCoefficient:nat := 2000000*NatPower(13, 14)

// Fixed output-size envelope in canonical source instance size.
ghost const SetCoverToCDPCOutputSizeCoefficient:nat := 64*NatPower(13, 5)

// Fixed certificate-size envelope in canonical instance size.
ghost const CDPCCertificateSizeCoefficient:nat := 3
