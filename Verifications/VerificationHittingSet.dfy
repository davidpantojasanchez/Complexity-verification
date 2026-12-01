include "../Budgets/BudgetsHittingSet.dfy"
include "../Problems/HittingSet.dfy"
include "../Problems/SetSystemRepresentation.dfy"
include "../Arithmetic/CostedArithmetic.dfy"
include "../Collections/ConcreteSet.dfy"
include "../Foundations/LoopCosts.dfy"

/*
NP membership of Hitting Set in the weighted counter model:
(1) Short-certificate completeness: every positive valid instance has a correct
    certificate whose size is bounded by a polynomial in the instance size.
(2) Absence of false positives: no certificate wrongly accepts a negative instance.
(3) Total polynomial verification: the verifier runs in polynomial time in the
    combined instance + certificate size on all inputs, including rejects.
HittingSetHasShortCertificate proves (1), and VerifyHittingSet proves (2) and (3),
including IsPolynomial witnesses from BudgetsHittingSet.dfy.
*/

// Every positive instance has a correct certificate of polynomial size.
ghost method HittingSetHasShortCertificate<T>(instance:SetSystemInstance<T>) returns (certificate:Set<T>)
  requires instance.universe.DefaultUniverse() && instance.sets.DefaultUniverse()
  requires HittingSetValidInstance(instance.Model())
  requires HittingSet(instance.Model())
  ensures fresh(certificate)
  ensures certificate.DefaultUniverse()
  ensures HittingSetCertificate(instance.Model(), certificate.Model())
  ensures forall weight:T -> nat ::
    certificate.Size(weight) <= BudgetHittingSetCertificateSize(instance.Size(weight))
  ensures IsPolynomial(BudgetHittingSetCertificateSize)
{
  assert IsPolynomial(BudgetHittingSetCertificateSize) by {
    hitting_set_certificate_size_is_polynomial();
  }
  var certificateModel :| certificateModel <= instance.universe.Model() &&
    HittingSetCertificate(instance.Model(), certificateModel);
  certificate := new ConcreteSet<T>(certificateModel);
  forall weight:T -> nat
    ensures certificate.Size(weight) <= BudgetHittingSetCertificateSize(instance.Size(weight))
  {
    hitting_set_certificate_instance_size_bound(instance, certificate, weight);
  }
}


// Polynomial verification in the weighted counter model, including rejected certificates.
method VerifyHittingSet<T>(
    instance:SetSystemInstance<T>, certificate:Set<T>, ghost weight:T -> nat, ghost counter_in:nat := 0)
    returns (accepted:bool, ghost counter:nat)
  // Representation in
  requires instance.universe.DefaultUniverse() && instance.sets.DefaultUniverse() && certificate.DefaultUniverse()
  // State in
  requires HittingSetValidInstance(instance.Model())
  // State out
  ensures accepted == HittingSetCertificate(instance.Model(), certificate.Model())
  ensures accepted ==> HittingSet(instance.Model())
  // Cost
  ensures counter_in < counter <= counter_in + BudgetVerifyHittingSet(HittingSetInputSize(instance, certificate, weight))
  ensures IsPolynomial(BudgetVerifyHittingSet)
{
  assert IsPolynomial(BudgetVerifyHittingSet) by {
    verify_hitting_set_is_polynomial();
  }
  var U, S, k := instance.universe, instance.sets, instance.k;
  verify_hitting_set_input_bound(instance, certificate, weight);
  ghost var n := HittingSetInputSizeBound(instance, certificate, weight);
  ghost var context := SetContext(weight, n);
  ghost var primitiveBudget := BudgetOperation(n);

  var certificateCardinality:nat;
  certificateCardinality, counter := certificate.Count(counter_in, context);
  var fits:bool;
  nat_bits_linear_bound(certificateCardinality);
  fits, counter := LessEqualNat(certificateCardinality, k, counter);
  if !fits {
    return false, counter;
  }

  var contained:bool;
  contained, counter := CheckHittingSetSubset(certificate, U, counter, weight, n);
  if !contained {
    return false, counter;
  }

  var remainingSets:SetSet<T> := S;
  var remainingSetsEmpty:bool;
  remainingSetsEmpty, counter := remainingSets.IsEmpty(counter, context);
  accepted := true;

  ghost var loopBase := counter_in + 3*primitiveBudget + BudgetCheckHittingSetSubset(n);
  linear_loop_budget_zero(loopBase, BudgetCheckHittingSetMember(n));
  while !remainingSetsEmpty && accepted
    // Progress
    decreases remainingSets.Cardinality()
    invariant remainingSetsEmpty == (remainingSets.Model() == {})
    // Representation
    invariant remainingSets.Within(S)
    // State
    invariant accepted == HitsAllSets(S.Model() - remainingSets.Model(), certificate.Model())
    // Cost
    invariant counter_in < counter
    invariant counter <= LinearLoopBudget(loopBase, BudgetCheckHittingSetMember(n),
      S.Cardinality() - remainingSets.Cardinality())
  {
    linear_loop_budget_step(loopBase, BudgetCheckHittingSetMember(n), S.Cardinality() - remainingSets.Cardinality());
    accepted, remainingSets, remainingSetsEmpty, counter := CheckHittingSetMember(
      S, certificate, remainingSets, counter, weight, n);
  }
  assert accepted ==> S.Model() - remainingSets.Model() == S.Model();
  linear_loop_budget_bound(loopBase, BudgetCheckHittingSetMember(n), S.Cardinality() - remainingSets.Cardinality(), n);
}


method CheckHittingSetSubset<T>(certificate:Set<T>, universe:Set<T>, ghost counter_in:nat, ghost weight:T -> nat, ghost n:nat)
    returns (contained:bool, ghost counter:nat)
  // Representation in
  requires certificate.Valid() && universe.Valid()
  requires certificate.SizeBound(weight) <= n && universe.SizeBound(weight) <= n
  // State out
  ensures contained == (certificate.Model() <= universe.Model())
  // Cost
  ensures counter_in < counter <= counter_in + BudgetCheckHittingSetSubset(n)
{
  ghost var context := SetContext(weight, n);
  var remaining:Set<T> := certificate;
  var remainingEmpty:bool;
  remainingEmpty, counter := remaining.IsEmpty(counter_in, context);
  contained := true;

  ghost var loopBase := counter_in + BudgetOperation(n);
  linear_loop_budget_zero(loopBase, BudgetCheckHittingSetElement(n));
  while !remainingEmpty && contained
    // Progress
    decreases remaining.Cardinality()
    invariant remainingEmpty == (remaining.Model() == {})
    // Representation
    invariant remaining.Within(certificate)
    // State
    invariant contained == ((certificate.Model() - remaining.Model()) <= universe.Model())
    // Cost
    invariant counter_in < counter
    invariant counter <= LinearLoopBudget(loopBase, BudgetCheckHittingSetElement(n),
      certificate.Cardinality() - remaining.Cardinality())
  {
    linear_loop_budget_step(loopBase, BudgetCheckHittingSetElement(n), certificate.Cardinality() - remaining.Cardinality());
    ghost var element:T;
    contained, remaining, remainingEmpty, element, counter := CheckHittingSetElement(
      certificate, universe, remaining, counter, context);
  }
  linear_loop_budget_bound(loopBase, BudgetCheckHittingSetElement(n), certificate.Cardinality() - remaining.Cardinality(), n);
}


method CheckHittingSetMember<T>(sets:SetSet<T>, certificate:Set<T>, remainingSets:SetSet<T>,
    ghost counter_in:nat, ghost weight:T -> nat, ghost n:nat)
    returns (hit:bool, remainingSetsOut:SetSet<T>, remainingSetsOutEmpty:bool, ghost counter:nat)
  // Progress in
  requires remainingSets.Model() != {}
  // Representation in
  requires sets.SizeBound(weight) <= n && certificate.SizeBound(weight) <= n
  requires remainingSets.Within(sets) && certificate.Valid()
  // State in
  requires HitsAllSets(sets.Model() - remainingSets.Model(), certificate.Model())
  // Progress out
  ensures remainingSetsOut.Cardinality() == remainingSets.Cardinality() - 1
  ensures remainingSetsOutEmpty == (remainingSetsOut.Model() == {})
  // Representation out
  ensures remainingSetsOut.Within(sets)
  // State out
  ensures hit == HitsAllSets(sets.Model() - remainingSetsOut.Model(), certificate.Model())
  // Cost
  ensures counter_in < counter <= counter_in + BudgetCheckHittingSetMember(n)
{
  ghost var context := SetContext(weight, n);
  ghost var primitiveBudget := BudgetOperation(n);
  remainingSets.within_bound(sets, context);
  var member:Set<T>;
  member, counter := remainingSets.Pick(counter_in, context);
  remainingSetsOut, counter := remainingSets.Remove(member, counter, context);

  var remainingElements:Set<T> := member;
  var remainingElementsEmpty:bool;
  remainingElementsEmpty, counter := remainingElements.IsEmpty(counter, context);
  hit := false;

  ghost var loopBase := counter_in + 3*primitiveBudget;
  linear_loop_budget_zero(loopBase, BudgetCheckHittingSetElement(n));
  while !remainingElementsEmpty && !hit
    // Progress
    decreases remainingElements.Cardinality()
    invariant remainingElementsEmpty == (remainingElements.Model() == {})
    // Representation
    invariant remainingElements.Within(member)
    // State
    invariant hit == (certificate.Model() * (member.Model() - remainingElements.Model()) != {})
    // Cost
    invariant counter_in < counter
    invariant counter <= LinearLoopBudget(loopBase, BudgetCheckHittingSetElement(n),
      member.Cardinality() - remainingElements.Cardinality())
  {
    linear_loop_budget_step(loopBase, BudgetCheckHittingSetElement(n), member.Cardinality() - remainingElements.Cardinality());
    ghost var element:T;
    hit, remainingElements, remainingElementsEmpty, element, counter := CheckHittingSetElement(
      member, certificate, remainingElements, counter, context);
  }
  linear_loop_budget_bound(loopBase, BudgetCheckHittingSetElement(n), member.Cardinality() - remainingElements.Cardinality(), n);

  remainingSetsOutEmpty, counter := remainingSetsOut.IsEmpty(counter, context);
  assert sets.Model() - remainingSetsOut.Model() == sets.Model() - remainingSets.Model() + {member.Model()};
}


method CheckHittingSetElement<T>(source:Set<T>, target:Set<T>, remaining:Set<T>,
    ghost counter_in:nat, ghost context:SetContext<T>)
    returns (found:bool, remainingOut:Set<T>, remainingOutEmpty:bool, ghost element:T, ghost counter:nat)
  // Progress in
  requires remaining.Model() != {}
  // Representation in
  requires source.SizeBound(context.weight) <= context.bound && target.SizeBound(context.weight) <= context.bound
  requires remaining.Within(source) && target.Valid()
  // Progress out
  ensures remainingOut.Cardinality() == remaining.Cardinality() - 1
  ensures remainingOutEmpty == (remainingOut.Model() == {})
  // Representation out
  ensures remainingOut.Within(source)
  // State out
  ensures element in remaining.Model()
  ensures remainingOut.Model() == remaining.Model() - {element}
  ensures found == (element in target.Model())
  // Cost
  ensures counter_in < counter <= counter_in + BudgetCheckHittingSetElement(context.bound)
{
  remaining.within_bound(source, context);
  var picked:T;
  picked, counter := remaining.Pick(counter_in, context);
  found, counter := target.Contains(picked, counter, context);
  remainingOut, counter := remaining.Remove(picked, counter, context);
  remainingOutEmpty, counter := remainingOut.IsEmpty(counter, context);
  element := picked;
}
