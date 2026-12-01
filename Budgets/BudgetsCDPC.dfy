include "BudgetsRelabeling.dfy"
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
Formally demonstrates that the function bounds established in the verifications and 
transformations (verification time, transformation time, short certificate size, and
transformation output size) are polynomial, using the generic and reusable IsPolynomial
and HasPolynomialBound predicates.
*/

// Main results

lemma verify_cdpc_is_polynomial()
  ensures HasPolynomialBound(BudgetVerifyCDPC, VerifyCDPCBudgetCoefficient, 18)
  ensures IsPolynomial(BudgetVerifyCDPC)
  ensures IsMonotonic(BudgetVerifyCDPC)
{
  polynomial_witness(BudgetVerifyCDPC, VerifyCDPCBudgetCoefficient, 18);
  power_budget_is_monotonic(BudgetVerifyCDPC, VerifyCDPCBudgetCoefficient, 18);
}

lemma cdpc_certificate_size_is_polynomial()
  ensures HasPolynomialBound(BudgetCDPCCertificateSize, CDPCCertificateSizeCoefficient, 3)
  ensures IsPolynomial(BudgetCDPCCertificateSize)
  ensures IsMonotonic(BudgetCDPCCertificateSize)
{
  polynomial_witness(BudgetCDPCCertificateSize, CDPCCertificateSizeCoefficient, 3);
  power_budget_is_monotonic(BudgetCDPCCertificateSize, CDPCCertificateSizeCoefficient, 3);
}

// Optional corollary (not strictly required under Arora-Barak's |x| + |u| bound):
// polynomiality of verification time in instance size alone for short certificates.
lemma verify_cdpc_short_is_polynomial()
  ensures HasPolynomialBound(BudgetVerifyCDPCShort,
    ShortCertificateTimeCoefficient(VerifyCDPCBudgetCoefficient, 18, CDPCCertificateSizeCoefficient), 54)
  ensures IsPolynomial(BudgetVerifyCDPCShort)
{
  reveal BudgetVerifyCDPCShort();
  verify_cdpc_is_polynomial();
  short_certificate_time_is_polynomial(
    BudgetVerifyCDPCShort, VerifyCDPCBudgetCoefficient, 18,
    CDPCCertificateSizeCoefficient, 3);
}

lemma transform_sc_cdpc_is_polynomial()
  ensures HasPolynomialBound(BudgetTransformSetCoverToCDPC, SetCoverToCDPCBudgetCoefficient, 56)
  ensures IsPolynomial(BudgetTransformSetCoverToCDPC)
  ensures IsMonotonic(BudgetTransformSetCoverToCDPC)
{
  polynomial_witness(BudgetTransformSetCoverToCDPC, SetCoverToCDPCBudgetCoefficient, 56);
  power_budget_is_monotonic(BudgetTransformSetCoverToCDPC, SetCoverToCDPCBudgetCoefficient, 56);
}

lemma sc_cdpc_output_size_is_polynomial()
  ensures HasPolynomialBound(BudgetSetCoverToCDPCOutputSize, SetCoverToCDPCOutputSizeCoefficient, 20)
  ensures IsPolynomial(BudgetSetCoverToCDPCOutputSize)
  ensures IsMonotonic(BudgetSetCoverToCDPCOutputSize)
{
  polynomial_witness(BudgetSetCoverToCDPCOutputSize, SetCoverToCDPCOutputSizeCoefficient, 20);
  power_budget_is_monotonic(BudgetSetCoverToCDPCOutputSize, SetCoverToCDPCOutputSizeCoefficient, 20);
}

lemma relabel_cdpc_is_polynomial()
  ensures HasPolynomialBound(BudgetRelabelCDPC, RelabelCDPCBudgetCoefficient, 44)
  ensures IsPolynomial(BudgetRelabelCDPC)
  ensures IsMonotonic(BudgetRelabelCDPC)
{
  polynomial_witness(BudgetRelabelCDPC, RelabelCDPCBudgetCoefficient, 44);
  power_budget_is_monotonic(BudgetRelabelCDPC, RelabelCDPCBudgetCoefficient, 44);
}

lemma relabel_cdpc_output_size_is_polynomial()
  ensures HasPolynomialBound(BudgetRelabelCDPCOutputSize, RelabelCDPCOutputSizeCoefficient, 12)
  ensures IsPolynomial(BudgetRelabelCDPCOutputSize)
  ensures IsMonotonic(BudgetRelabelCDPCOutputSize)
{
  polynomial_witness(BudgetRelabelCDPCOutputSize, RelabelCDPCOutputSizeCoefficient, 12);
  power_budget_is_monotonic(BudgetRelabelCDPCOutputSize, RelabelCDPCOutputSizeCoefficient, 12);
}

// Other results and auxiliary lemmas

// Bounds in canonical sizes

// With a short certificate, the verifier budget is bounded in the instance size alone.
// Optional corollary (not strictly required under Arora-Barak's |x| + |u| bound).
lemma verify_cdpc_short_input_bound<Q(!new)>(instance:CDPCInstance<Q>, interview:Interview<Q>, weight:Q -> nat)
  requires interview.Size(weight) <= BudgetCDPCCertificateSize(instance.Size(weight))
  ensures BudgetVerifyCDPC(CDPCInputSize(instance, interview, weight)) <=
    BudgetVerifyCDPCShort(instance.Size(weight))
{
  reveal BudgetVerifyCDPCShort();
  verify_cdpc_is_polynomial();
  cdpc_certificate_size_is_polynomial();
  short_certificate_time_bound(
    BudgetVerifyCDPC, BudgetCDPCCertificateSize,
    VerifyCDPCBudgetCoefficient, 18, CDPCCertificateSizeCoefficient, 3,
    instance.Size(weight), interview.Size(weight));
}

lemma verify_cdpc_input_bound<Q(!new)>(instance:CDPCInstance<Q>, interview:Interview<Q>, weight:Q -> nat)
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
  polynomial_size_substitution(input, size, BudgetVerifyCDPCPhase(size), 32, 3, 672, 6);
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

lemma transform_sc_cdpc_input_bound<T(!new)>(instance:SetSystemInstance<T>, weight:T -> nat)
  requires instance.universe.DefaultUniverse() && instance.sets.DefaultUniverse()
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

lemma transform_sc_cdpc_output_size_bound<T(!new)>(
    instance:SetSystemInstance<T>, r:CDPCSetInstance<T>, weight:T -> nat, n:nat, bits:nat)
  requires instance.universe.DefaultUniverse() && instance.sets.DefaultUniverse()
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
  ensures BudgetVerifyCDPCPhase(n) <= 672*NatPower(n+1, 6)
{
  reveal BudgetVerifyCDPCPhase();
  cdpc_helper_budget_polynomial(n);
  polynomial_product_bound(n, n, 6*BudgetOperation(n), 1, 24, 1, 3);
  polynomial_product_bound(n, 2*n, BudgetCDPCNode(n), 2, 324, 1, 5);
  polynomial_sum_bound(n, n*(6*BudgetOperation(n)), (2*n)*BudgetCDPCNode(n), 24, 648, 4, 6, 6);
}

// Fixed polynomial bounds for the helper phase, independent of the input.
lemma {:isolate_assertions} cdpc_helper_budget_polynomial(n:nat)
  ensures BudgetOperation(n) <= 4*NatPower(n+1, 3)
  ensures BudgetCDPCSum(n) <= 32*NatPower(n+1, 4)
  ensures BudgetCDPCFilter(n) <= 28*NatPower(n+1, 4)
  ensures BudgetCDPCClassification(n) <= 116*NatPower(n+1, 4)
  ensures BudgetCDPCPrivateQuestion(n) <= 84*NatPower(n+1, 4)
  ensures BudgetCDPCPrivacy(n) <= 132*NatPower(n+1, 5)
  ensures BudgetCDPCNode(n) <= 324*NatPower(n+1, 5)
{
  reveal BudgetCDPCSum(), BudgetCDPCFilter(),
    BudgetCDPCClassification(), BudgetCDPCPrivateQuestion(), BudgetCDPCPrivacy(), BudgetCDPCNode();
  budget_operation_polynomial(n);
  polynomial_product_bound(n, n, 7*BudgetOperation(n), 1, 28, 1, 3);
  polynomial_product_bound(n, n, 6*BudgetOperation(n), 1, 24, 1, 3);
  polynomial_sum_bound(n, BudgetOperation(n), n*(7*BudgetOperation(n)), 4, 28, 3, 4, 4);
  polynomial_sum_bound(n, BudgetOperation(n), n*(6*BudgetOperation(n)), 4, 24, 3, 4, 4);
  polynomial_product_bound(n, 2*n+1, n, 2, 1, 1, 1);
  multiplication_associative(2, 2*n+1, n);
  nat_multiplication_monotonic(2, (2*n+1)*n, 2*NatPower(n+1, 2));
  polynomial_degree_weaken(n, 4+4*(3*n+1), 12, 1, 2);
  polynomial_degree_weaken(n, 4 + 2*(2*n+1)*n + 4*(3*n+1), 26, 2, 3);
  assert BudgetCDPCComparisonArithmetic(n) <= 26*NatPower(n+1, 3);
  polynomial_sum_bound(n, 2*BudgetCDPCSum(n), 2*BudgetCDPCComparisonArithmetic(n), 64, 52, 4, 3, 4);
  polynomial_sum_bound(n, BudgetCDPCSum(n), 2*BudgetCDPCComparisonArithmetic(n), 32, 52, 4, 3, 4);
  polynomial_sum_bound(n, BudgetCDPCPrivateQuestion(n), 3*BudgetOperation(n), 84, 12, 4, 3, 4);
  polynomial_product_bound(n, n, BudgetCDPCPrivateQuestion(n)+3*BudgetOperation(n), 1, 96, 1, 4);
  polynomial_sum_bound(n, BudgetCDPCSum(n), BudgetOperation(n), 32, 4, 4, 3, 4);
  polynomial_sum_bound(n, BudgetCDPCSum(n)+BudgetOperation(n), n*(BudgetCDPCPrivateQuestion(n)+3*BudgetOperation(n)), 36, 96, 4, 5, 5);
  polynomial_sum_bound(n, 5*BudgetOperation(n), 2*BudgetCDPCFilter(n)+BudgetCDPCClassification(n), 20, 172, 3, 4, 4);
  polynomial_sum_bound(n, 5*BudgetOperation(n)+2*BudgetCDPCFilter(n)+BudgetCDPCClassification(n), BudgetCDPCPrivacy(n), 192, 132, 4, 5, 5);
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
  requires instance.universe.DefaultUniverse() && instance.sets.DefaultUniverse()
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

lemma cdpc_set_instance_size_bound_polynomial<T>(instance:CDPCSetInstance<T>, weight:T -> nat)
  ensures instance.SizeBound(weight) <= 35*NatPower(instance.Size(weight)+1, 4)
{
  reveal instance.SizeBound();
  var size := instance.Size(weight);
  polynomial_base_monotonic(instance.questions.Size(weight)+1, size+1, 3);
  polynomial_degree_weaken(size, instance.questions.SizeBound(weight), 7, 3, 4);
  polynomial_base_monotonic(instance.privateQuestions.Size(weight)+1, size+1, 3);
  polynomial_degree_weaken(size, instance.privateQuestions.SizeBound(weight), 7, 3, 4);
  polynomial_base_monotonic(instance.fitness.Size(weight, BoolBits, BoolBits)+1, size+1, 4);
  polynomial_base_monotonic(instance.multiplicity.Size(weight, BoolBits, NatBits)+1, size+1, 4);
  polynomial_sum_bound(size, instance.questions.SizeBound(weight), instance.privateQuestions.SizeBound(weight), 7, 7, 4, 4, 4);
  polynomial_sum_bound(size, instance.fitness.SizeBound(weight, BoolBits, BoolBits),
    instance.multiplicity.SizeBound(weight, BoolBits, NatBits), 10, 10, 4, 4, 4);
  polynomial_sum_bound(size,
    instance.questions.SizeBound(weight)+instance.privateQuestions.SizeBound(weight),
    instance.fitness.SizeBound(weight, BoolBits, BoolBits)+instance.multiplicity.SizeBound(weight, BoolBits, NatBits),
    14, 20, 4, 4, 4);
  monomial_bound(5+CDPCThresholdsBits(instance.thresholds), size, 1, 4);
  assert 5+CDPCThresholdsBits(instance.thresholds) <= NatPower(size+1, 4) by {
    assert NatPower(5+CDPCThresholdsBits(instance.thresholds), 1) == 5+CDPCThresholdsBits(instance.thresholds) by {
      assert NatPower(5+CDPCThresholdsBits(instance.thresholds), 0) == 1;
    }
  }
  polynomial_sum_bound(size,
    instance.questions.SizeBound(weight)+instance.privateQuestions.SizeBound(weight)+
      instance.fitness.SizeBound(weight, BoolBits, BoolBits)+instance.multiplicity.SizeBound(weight, BoolBits, NatBits),
    5+CDPCThresholdsBits(instance.thresholds), 34, 1, 4, 4, 4);
}

lemma relabel_cdpc_input_bound<T>(instance:CDPCSetInstance<T>, weight:T -> nat)
  ensures BudgetRelabelCDPCPhase(instance.SizeBound(weight)) <= BudgetRelabelCDPC(instance.Size(weight))
{
  var L := instance.Size(weight);
  var n := instance.SizeBound(weight);
  cdpc_set_instance_size_bound_polynomial(instance, weight);
  relabel_phase_polynomials(n);
  polynomial_sum_bound(n, BudgetNumberSetsPhase(n), BudgetRelabelSetSetPhase(n), 3000, 3500, 10, 10, 10);
  polynomial_sum_bound(n, BudgetNumberSetsPhase(n)+BudgetRelabelSetSetPhase(n),
    BudgetRelabelSetSetPhase(n), 6500, 3500, 10, 10, 10);
  polynomial_sum_bound(n, BudgetRelabelCandidateTablePhase(n), BudgetRelabelCandidateTablePhase(n), 7500, 7500, 11, 11, 11);
  polynomial_sum_bound(n,
    BudgetNumberSetsPhase(n)+BudgetRelabelSetSetPhase(n)+BudgetRelabelSetSetPhase(n),
    BudgetRelabelCandidateTablePhase(n)+BudgetRelabelCandidateTablePhase(n),
    10000, 15000, 10, 11, 11);
  polynomial_size_substitution(L, n, BudgetRelabelCDPCPhase(n), 35, 4, 25000, 11);
}

lemma relabel_cdpc_output_size_bound<T>(
    instance:CDPCSetInstance<T>, output:CDPCInstance<nat>, weight:T -> nat)
  requires output.questions.SizeBound(NatBits) <= RelabelSizeBound(instance.SizeBound(weight))
  requires output.privateQuestions.SizeBound(NatBits) <= RelabelSizeBound(instance.SizeBound(weight))
  requires output.fitness.SizeBound(NatBits, BoolBits, BoolBits) <= RelabelSizeBound(instance.SizeBound(weight))
  requires output.multiplicity.SizeBound(NatBits, BoolBits, NatBits) <= RelabelSizeBound(instance.SizeBound(weight))
  requires output.thresholds == instance.thresholds
  ensures output.Size(NatBits) <= BudgetRelabelCDPCOutputSize(instance.Size(weight))
{
  var L := instance.Size(weight);
  var n := instance.SizeBound(weight);
  cdpc_set_instance_size_bound_polynomial(instance, weight);
  relabel_bounds(n);
  assert output.questions.Size(NatBits) <= 4*NatPower(n+1, 3);
  assert output.privateQuestions.Size(NatBits) <= 4*NatPower(n+1, 3);
  assert output.fitness.Size(NatBits, BoolBits, BoolBits) <= 4*NatPower(n+1, 3);
  assert output.multiplicity.Size(NatBits, BoolBits, NatBits) <= 4*NatPower(n+1, 3);
  assert 5+CDPCThresholdsBits(output.thresholds) <= n by { reveal instance.SizeBound(); }
  monomial_bound(5+CDPCThresholdsBits(output.thresholds), n, 1, 3);
  assert 5+CDPCThresholdsBits(output.thresholds) <= NatPower(n+1, 3) by {
    assert NatPower(5+CDPCThresholdsBits(output.thresholds), 1) == 5+CDPCThresholdsBits(output.thresholds) by {
      assert NatPower(5+CDPCThresholdsBits(output.thresholds), 0) == 1;
    }
  }
  polynomial_sum_bound(n, output.questions.Size(NatBits), output.privateQuestions.Size(NatBits), 4, 4, 3, 3, 3);
  polynomial_sum_bound(n, output.fitness.Size(NatBits, BoolBits, BoolBits),
    output.multiplicity.Size(NatBits, BoolBits, NatBits), 4, 4, 3, 3, 3);
  polynomial_sum_bound(n,
    output.questions.Size(NatBits)+output.privateQuestions.Size(NatBits),
    output.fitness.Size(NatBits, BoolBits, BoolBits)+output.multiplicity.Size(NatBits, BoolBits, NatBits),
    8, 8, 3, 3, 3);
  polynomial_sum_bound(n,
    output.questions.Size(NatBits)+output.privateQuestions.Size(NatBits)+
      output.fitness.Size(NatBits, BoolBits, BoolBits)+output.multiplicity.Size(NatBits, BoolBits, NatBits),
    5+CDPCThresholdsBits(output.thresholds), 16, 1, 3, 3, 3);
  polynomial_size_substitution(L, n, output.Size(NatBits), 35, 4, 17, 3);
}

// Public budgets in canonical sizes

ghost function BudgetVerifyCDPC(n:nat):nat
{ VerifyCDPCBudgetCoefficient*NatPower(n+1, 18) }

ghost function BudgetCDPCCertificateSize(n:nat):nat
{ CDPCCertificateSizeCoefficient*NatPower(n+1, 3) }

// Optional corollary (not strictly required under Arora-Barak's |x| + |u| bound):
// polynomial verifier bound in instance size alone when given a short certificate.
ghost function {:opaque} BudgetVerifyCDPCShort(n:nat):nat
{
  ShortCertificateTimeBound(
    n, VerifyCDPCBudgetCoefficient, 18, CDPCCertificateSizeCoefficient, 3)
}

ghost function BudgetTransformSetCoverToCDPC(n:nat):nat
{ SetCoverToCDPCBudgetCoefficient*NatPower(n+1, 56) }

ghost function BudgetSetCoverToCDPCOutputSize(n:nat):nat
{ SetCoverToCDPCOutputSizeCoefficient*NatPower(n+1, 20) }

ghost function BudgetRelabelCDPC(n:nat):nat
{ RelabelCDPCBudgetCoefficient*NatPower(n+1, 44) }

ghost function BudgetRelabelCDPCOutputSize(n:nat):nat
{ RelabelCDPCOutputSizeCoefficient*NatPower(n+1, 12) }

ghost function BudgetRelabelCDPCPhase(n:nat):nat
{
  BudgetNumberSetsPhase(n) + BudgetRelabelSetSetPhase(n) + BudgetRelabelSetSetPhase(n) +
    BudgetRelabelCandidateTablePhase(n) + BudgetRelabelCandidateTablePhase(n)
}

// Phase budgets and supporting measures

ghost function {:opaque} BudgetVerifyCDPCPhase(n:nat):(budget:nat)
  ensures n*(6*BudgetOperation(n)) <= budget
  ensures n*(6*BudgetOperation(n))+(2*n)*BudgetCDPCNode(n) <= budget
{
  n*(6*BudgetOperation(n))+(2*n)*BudgetCDPCNode(n)
}

ghost function {:opaque} BudgetCDPCNode(n:nat):(budget:nat)
  ensures 5*BudgetOperation(n)+2*BudgetCDPCFilter(n)+BudgetCDPCClassification(n)+BudgetCDPCPrivacy(n) <= budget
{ 5*BudgetOperation(n)+2*BudgetCDPCFilter(n)+BudgetCDPCClassification(n)+BudgetCDPCPrivacy(n) }

ghost function {:opaque} BudgetCDPCFilter(n:nat):(budget:nat)
  ensures BudgetOperation(n)+n*(6*BudgetOperation(n)) <= budget
{ BudgetOperation(n)+n*(6*BudgetOperation(n)) }

ghost function {:opaque} BudgetCDPCClassification(n:nat):(budget:nat)
  ensures 2*BudgetCDPCSum(n)+2*BudgetCDPCComparisonArithmetic(n) <= budget
{ 2*BudgetCDPCSum(n)+2*BudgetCDPCComparisonArithmetic(n) }

ghost function {:opaque} BudgetCDPCSum(n:nat):(budget:nat)
  ensures BudgetOperation(n)+n*(7*BudgetOperation(n)) <= budget
{ BudgetOperation(n)+n*(7*BudgetOperation(n)) }

// Rational comparison includes cross-products and comparisons at their actual
// operand lengths. n bounds both stored thresholds and population lengths.
ghost function BudgetCDPCComparisonArithmetic(n:nat):nat
{ 4 + 2*(2*n+1)*n + 4*(3*n+1) }

ghost function {:opaque} BudgetCDPCPrivacy(n:nat):(budget:nat)
  ensures BudgetCDPCSum(n)+BudgetOperation(n)+n*(BudgetCDPCPrivateQuestion(n)+3*BudgetOperation(n)) <= budget
{ BudgetCDPCSum(n)+BudgetOperation(n)+n*(BudgetCDPCPrivateQuestion(n)+3*BudgetOperation(n)) }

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
  ensures CostNewSet() <= budget
  ensures CostNewMap() <= budget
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
ghost const VerifyCDPCBudgetCoefficient:nat := 672*NatPower(33, 6)

// Fixed cost envelope in canonical source instance size.
ghost const SetCoverToCDPCBudgetCoefficient:nat := 2000000*NatPower(13, 14)

// Fixed output-size envelope in canonical source instance size.
ghost const SetCoverToCDPCOutputSizeCoefficient:nat := 64*NatPower(13, 5)

// Fixed certificate-size envelope in canonical instance size.
ghost const CDPCCertificateSizeCoefficient:nat := 3

// Fixed cost and output-size envelopes for CDPC relabeling.
ghost const RelabelCDPCBudgetCoefficient:nat := 25000*NatPower(36, 11)
ghost const RelabelCDPCOutputSizeCoefficient:nat := 17*NatPower(36, 3)
