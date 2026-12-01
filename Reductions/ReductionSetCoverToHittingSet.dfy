include "../Problems/HittingSet.dfy"
include "../Problems/SetCover.dfy"
include "SetSystemIncidence.dfy"

/*
Reduction Set Cover -> Hitting Set

SetCoverToHittingSet is the transformation function.

set_cover_to_hitting_set is the lemma that demonstrates the mathematical
correctness of the reduction.
*/

// A set cover becomes a hitting set over the incidence sets.
ghost function SetCoverToHittingSet<T>(instance:SetCoverModel<T>) : (r:HittingSetModel<set<T>>)
  requires SetCoverValidInstance(instance)
  ensures HittingSetValidInstance(r)
{
  var U, S := instance.universe, instance.sets;
  SetSystemModel(S, IncidenceFamily(U, S), instance.k)
}

// The construction preserves solutions in both directions.
lemma set_cover_to_hitting_set<T>(instance:SetCoverModel<T>)
  requires SetCoverValidInstance(instance)
  ensures SetCover(instance) <==> HittingSet(SetCoverToHittingSet(instance))
{
  sc_hs_backward(instance);
  sc_hs_forward(instance);
}

// A hitting set of incidence sets covers the original universe.
lemma sc_hs_backward<T>(instance:SetCoverModel<T>)
  requires SetCoverValidInstance(instance)
  ensures SetCover(instance) <== HittingSet(SetCoverToHittingSet(instance))
{
  var U, S := instance.universe, instance.sets;
  var target := SetCoverToHittingSet(instance);
  if HittingSet(target) {
    var C:set<set<T>> :| HittingSetCertificate(target, C);
    assert HittingSetCertificate(target, C);
    // Each incidence set meets C, so every element is covered.
    forall u | u in U
      ensures exists s | s in C :: u in s
    {
      var incidence := IncidentSets(S, u);
      assert incidence in target.sets && incidence * C != {};
      var s :| s in incidence * C;
      assert u in s;
    }
    assert SetCoverCertificate(instance, C);
  }
}

// A cover hits every incidence set.
lemma sc_hs_forward<T>(instance:SetCoverModel<T>)
  requires SetCoverValidInstance(instance)
  ensures SetCover(instance) ==> HittingSet(SetCoverToHittingSet(instance))
{
  if SetCover(instance) {
    var U, S := instance.universe, instance.sets;
    var target := SetCoverToHittingSet(instance);
    var C:set<set<T>> :| SetCoverCertificate(instance, C);
    assert SetCoverCertificate(instance, C);
    forall incidence | incidence in target.sets
      ensures C * incidence != {}
    {
      var u :| u in U && incidence == IncidentSets(S, u);
      var member :| member in C && u in member;
      assert member in C * incidence;
    }
    assert HittingSetCertificate(target, C);
  }
}
