include "../Budgets/BudgetsSetCover.dfy"
include "../Problems/SetSystemRepresentation.dfy"
include "../Arithmetic/CostedArithmetic.dfy"
include "../Collections/ConcreteSet.dfy"
include "../Problems/SetCover.dfy"
include "../Collections/Set.dfy"
include "../Arithmetic/BitLengths.dfy"
include "../Foundations/CollectionLaws.dfy"
include "../Foundations/LoopCosts.dfy"

/*
NP membership of Set Cover in the weighted counter model:
(1) Short-certificate completeness: every positive valid instance has a correct
    certificate whose size is bounded by a polynomial in the instance size.
(2) Absence of false positives: no certificate wrongly accepts a negative instance.
(3) Total polynomial verification: the verifier runs in polynomial time in the
    combined instance + certificate size on all inputs, including rejects.
SetCoverHasShortCertificate proves (1), and VerifySetCover proves (2) and (3),
including IsPolynomial witnesses from BudgetsSetCover.dfy.
*/

// Every positive instance has an initialized, correct certificate of polynomial size.
ghost method SetCoverHasShortCertificate<T>(instance:SetSystemInstance<T>) returns (certificate:SetSet<T>)
  requires instance.universe.DefaultUniverse() && instance.sets.DefaultUniverse()
  requires SetCoverValidInstance(instance.Model())
  requires SetCover(instance.Model())
  ensures fresh(certificate)
  ensures certificate.DefaultUniverse()
  ensures SetCoverCertificate(instance.Model(), certificate.Model())
  ensures forall weight:T -> nat ::
    certificate.Size(weight) <= BudgetSetCoverCertificateSize(instance.Size(weight))
  ensures IsPolynomial(BudgetSetCoverCertificateSize)
{
  assert IsPolynomial(BudgetSetCoverCertificateSize) by {
    set_cover_certificate_size_is_polynomial();
  }
  var certificateModel :| certificateModel <= instance.sets.Model() && SetCoverCertificate(instance.Model(), certificateModel);
  certificate := new ConcreteSetSet<T>(certificateModel);
  forall weight:T -> nat
    ensures certificate.Size(weight) <= BudgetSetCoverCertificateSize(instance.Size(weight))
  {
    set_cover_certificate_instance_size_bound(instance, certificate, weight);
  }
}


// Polynomial verification of certificates, ensuring the absence of false positives.
method VerifySetCover<T>(
    instance:SetSystemInstance<T>, certificate:SetSet<T>, ghost weight:T -> nat, ghost counter_in:nat := 0)
    returns (accepted:bool, ghost counter:nat)
  // Representation in
  requires instance.universe.DefaultUniverse() && instance.sets.DefaultUniverse() && certificate.DefaultUniverse()
  // State in
  requires SetCoverValidInstance(instance.Model())
  // State out
  ensures accepted == SetCoverCertificate(instance.Model(), certificate.Model())
  ensures accepted ==> SetCover(instance.Model())
  // Cost
  ensures counter_in < counter <= counter_in + BudgetVerifySetCover(SetCoverInputSize(instance, certificate, weight))
  ensures IsPolynomial(BudgetVerifySetCover)
{
  assert IsPolynomial(BudgetVerifySetCover) by {
    verify_set_cover_is_polynomial();
  }
  var U, S, k := instance.universe, instance.sets, instance.k;
  verify_set_cover_input_bound(instance, certificate, weight);
  ghost var n := SetCoverInputSizeBound(instance, certificate, weight);
  ghost var context := SetContext(weight, n);
  ghost var primitiveBudget := BudgetOperation(n);

  var certificateCardinality:nat;
  certificateCardinality, counter := certificate.Count(counter_in, context);
  var fits:bool;
  nat_bits_linear_bound(certificateCardinality);
  fits, counter := LessEqualNat(certificateCardinality, k, counter);
  if (!fits) {
    return false, counter;
  }

  var isSubset:bool;
  isSubset, counter := IsSubset(certificate, S, counter, weight, n);
  if (!isSubset) {
    return false, counter;
  }

  var remainingUniverse:Set<T> := U;
  accepted := true;
  var remainingUniverseEmpty:bool;
  remainingUniverseEmpty, counter := remainingUniverse.IsEmpty(counter, context);

  ghost var loopBase := counter_in + 3*primitiveBudget + BudgetIsSubset(n);
  linear_loop_budget_zero(loopBase, BudgetCheckUniverseElement(n));
  while (!remainingUniverseEmpty && accepted)
    // Progress
    decreases remainingUniverse.Cardinality()
    invariant remainingUniverseEmpty == (remainingUniverse.Model() == {})
    // Representation
    invariant remainingUniverse.Within(U)
    // State
    invariant accepted == IsCover(U.Model() - remainingUniverse.Model(), certificate.Model())
    // Cost
    invariant counter_in < counter
    invariant counter <= LinearLoopBudget(loopBase, BudgetCheckUniverseElement(n),
      U.Cardinality() - remainingUniverse.Cardinality())
  {
    linear_loop_budget_step(loopBase, BudgetCheckUniverseElement(n), U.Cardinality() - remainingUniverse.Cardinality());
    accepted, remainingUniverse, remainingUniverseEmpty, counter := CheckUniverseElement(
      U, certificate, remainingUniverse, counter, weight, n);
  }
  assert accepted ==> U.Model() - remainingUniverse.Model() == U.Model();
  linear_loop_budget_bound(loopBase, BudgetCheckUniverseElement(n), U.Cardinality() - remainingUniverse.Cardinality(), n);
}


method IsSubset<T>(subset:SetSet<T>, superset:SetSet<T>, ghost counter_in:nat, ghost weight:T -> nat, ghost n:nat)
    returns (contained:bool, ghost counter:nat)
  // Representation in
  requires subset.SizeBound(weight) <= n && superset.SizeBound(weight) <= n
  requires subset.Valid() && superset.Valid()
  // State out
  ensures contained == (subset.Model() <= superset.Model())
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetIsSubset(n)
{
  ghost var context := SetContext(weight, n);
  ghost var primitiveBudget := BudgetOperation(n);
  contained := true;
  var remaining:SetSet<T> := subset;
  var remainingEmpty:bool;
  remainingEmpty, counter := remaining.IsEmpty(counter_in, context);

  ghost var loopBase := counter_in + primitiveBudget;
  linear_loop_budget_zero(loopBase, BudgetIsSubsetStep(n));
  while (!remainingEmpty)
    // Progress
    decreases remaining.Cardinality()
    invariant remainingEmpty == (remaining.Model() == {})
    // Representation
    invariant remaining.Within(subset)
    // State
    invariant contained == ((subset.Model() - remaining.Model()) <= superset.Model())
    // Cost
    invariant counter_in < counter
    invariant counter <= LinearLoopBudget(loopBase, BudgetIsSubsetStep(n),
      subset.Cardinality() - remaining.Cardinality())
  {
    linear_loop_budget_step(loopBase, BudgetIsSubsetStep(n), subset.Cardinality() - remaining.Cardinality());
    remaining, remainingEmpty, contained, counter := IsSubsetStep(
      subset, superset, remaining, counter, contained, weight, n);
  }
  linear_loop_budget_bound(loopBase, BudgetIsSubsetStep(n), subset.Cardinality() - remaining.Cardinality(), n);
}


method IsSubsetStep<T>(subset:SetSet<T>, superset:SetSet<T>, remaining:SetSet<T>,
    ghost counter_in:nat, contained:bool, ghost weight:T -> nat, ghost n:nat)
    returns (remainingOut:SetSet<T>, remainingOutEmpty:bool, containedOut:bool, ghost counter:nat)
  // Progress in
  requires remaining.Model() != {}
  // Representation in
  requires subset.SizeBound(weight) <= n && superset.SizeBound(weight) <= n
  requires remaining.Within(subset)
  requires superset.Valid()
  // State in
  requires contained == ((subset.Model() - remaining.Model()) <= superset.Model())
  // Progress out
  ensures remainingOut.Cardinality() == remaining.Cardinality() - 1
  ensures remainingOutEmpty == (remainingOut.Model() == {})
  // Representation out
  ensures remainingOut.Within(subset)
  // State out
  ensures containedOut == ((subset.Model() - remainingOut.Model()) <= superset.Model())
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetIsSubsetStep(n)
{
  ghost var context := SetContext(weight, n);
  remaining.within_bound(subset, context);
  var member:Set<T>;
  member, counter := remaining.Pick(counter_in, context);

  var memberInSuperset:bool;
  memberInSuperset, counter := superset.Contains(member, counter, context);
  containedOut := contained && memberInSuperset;

  remainingOut, counter := remaining.Remove(member, counter, context);
  remainingOutEmpty, counter := remainingOut.IsEmpty(counter, context);
}


method CheckUniverseElement<T>(U:Set<T>, certificate:SetSet<T>, remainingUniverse:Set<T>,
    ghost counter_in:nat, ghost weight:T -> nat, ghost n:nat)
    returns (covered:bool, remainingUniverseOut:Set<T>, remainingUniverseOutEmpty:bool, ghost counter:nat)
  // Progress in
  requires remainingUniverse.Model() != {}
  // Representation in
  requires U.SizeBound(weight) <= n && certificate.SizeBound(weight) <= n
  requires U.Valid()
  requires certificate.Valid()
  requires remainingUniverse.Within(U)
  // State in
  requires IsCover(U.Model() - remainingUniverse.Model(), certificate.Model())
  // Progress out
  ensures remainingUniverseOut.Cardinality() == remainingUniverse.Cardinality() - 1
  ensures remainingUniverseOutEmpty == (remainingUniverseOut.Model() == {})
  // Representation out
  ensures remainingUniverseOut.Within(U)
  // State out
  ensures covered == IsCover(U.Model() - remainingUniverseOut.Model(), certificate.Model())
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetCheckUniverseElement(n)
{
  ghost var context := SetContext(weight, n);
  ghost var primitiveBudget := BudgetOperation(n);
  remainingUniverse.within_bound(U, context);
  var element:T;
  element, counter := remainingUniverse.Pick(counter_in, context);
  remainingUniverseOut, counter := remainingUniverse.Remove(element, counter, context);

  var remainingCertificate:SetSet<T> := certificate;
  var elementCovered:bool := false;
  var remainingCertificateEmpty:bool;
  remainingCertificateEmpty, counter := remainingCertificate.IsEmpty(counter, context);
  ghost var setup := counter_in+3*primitiveBudget;
  assert counter <= setup;
  linear_loop_budget_zero(setup, BudgetCheckCoverSet(n));
  while (!remainingCertificateEmpty && !elementCovered)
    // Progress
    decreases remainingCertificate.Cardinality()
    invariant remainingCertificateEmpty == (remainingCertificate.Model() == {})
    // Representation
    invariant weight(element) <= n
    invariant remainingCertificate.Within(certificate)
    // State
    invariant elementCovered == (exists member | member in certificate.Model() - remainingCertificate.Model() :: element in member)
    // Cost
    invariant counter_in < counter
    invariant counter <= LinearLoopBudget(setup, BudgetCheckCoverSet(n),
      certificate.Cardinality()-remainingCertificate.Cardinality())
  {
    linear_loop_budget_step(setup, BudgetCheckCoverSet(n),
      certificate.Cardinality()-remainingCertificate.Cardinality());
    elementCovered, remainingCertificate, remainingCertificateEmpty, counter := CheckCoverSet(
      certificate, remainingCertificate, element, counter, weight, n);
  }
  linear_loop_budget_bound(setup, BudgetCheckCoverSet(n), certificate.Cardinality()-remainingCertificate.Cardinality(), n);
  covered := elementCovered;

  remainingUniverseOut.within_bound(U, context);
  remainingUniverseOutEmpty, counter := remainingUniverseOut.IsEmpty(counter, context);

  assert U.Model() - remainingUniverseOut.Model() == U.Model() - remainingUniverse.Model() + {element};
}


method CheckCoverSet<T>(certificate:SetSet<T>, remainingCertificate:SetSet<T>, element:T,
    ghost counter_in:nat, ghost weight:T -> nat, ghost n:nat)
    returns (elementCovered:bool, remainingCertificateOut:SetSet<T>, remainingCertificateOutEmpty:bool, ghost counter:nat)
  // Progress in
  requires remainingCertificate.Model() != {}
  // Representation in
  requires certificate.SizeBound(weight) <= n
  requires weight(element) <= n
  requires remainingCertificate.Within(certificate)
  // State in
  requires !(exists member | member in certificate.Model() - remainingCertificate.Model() :: element in member)
  // Progress out
  ensures remainingCertificateOut.Cardinality() == remainingCertificate.Cardinality() - 1
  ensures remainingCertificateOutEmpty == (remainingCertificateOut.Model() == {})
  // Representation out
  ensures remainingCertificateOut.Within(certificate)
  // State out
  ensures elementCovered == (exists member | member in certificate.Model() - remainingCertificateOut.Model() :: element in member)
  // Cost
  ensures counter_in < counter
  ensures counter <= counter_in + BudgetCheckCoverSet(n)
{
  ghost var context := SetContext(weight, n);
  remainingCertificate.within_bound(certificate, context);
  var member:Set<T>;
  member, counter := remainingCertificate.Pick(counter_in, context);
  elementCovered, counter := member.Contains(element, counter, context);
  remainingCertificateOut, counter := remainingCertificate.Remove(member, counter, context);
  remainingCertificateOutEmpty, counter := remainingCertificateOut.IsEmpty(counter, context);
}
