include "../Problems/HittingSet.dfy"
include "../Problems/SetCover.dfy"

/*
Reduction Hitting Set -> Set Cover.

Together with TransformationHittingSetToSetCover.dfy and PolynomialSetCover.dfy,
demonstrates the NP-hardness of Set Cover.

HittingSetToSetCover is the transformation function, which is implemented via a
method instrumented with a counter in TransformationHittingSetToSetCover.dfy.

hitting_set_to_set_cover_correct is the lemma that demonstrates the mathematical
correctness of the reduction.
*/

ghost function HittingSetToSetCover<T>(instance:HittingSetModel<T>) : (r:SetCoverModel<set<T>>)
  requires HittingSetValidInstance(instance)
  ensures SetCoverValidInstance(r)
  ensures {} !in instance.sets ==> r == SetSystemModel(instance.sets,
    (set u | u in instance.universe :: IncidentSets(instance.sets, u)), instance.k)
{
  var U, S := instance.universe, instance.sets;
  if {} in S then
    SetSystemModel(S, (set s | s in S :: {s}), 0) // The empty source set has no hitting set.
  else
    incidence_covers_setset(U, S);
    SetSystemModel(S, (set u | u in U :: IncidentSets(S, u)), instance.k)
}

lemma hitting_set_to_set_cover_correct<T(!new)>(instance:HittingSetModel<T>)
  requires HittingSetValidInstance(instance)
  ensures HittingSet(instance) <==> SetCover(HittingSetToSetCover(instance))
{
  hitting_set_to_set_cover_forward(instance);
  hitting_set_to_set_cover_backward(instance);
}

ghost function IncidentSets<T>(S:set<set<T>>, element:T) : (incidence:set<set<T>>)
  ensures incidence <= S
{ set s | s in S && element in s }

lemma incidence_covers_setset<T>(U:set<T>, S:set<set<T>>)
  requires SetSystemMembersWithinUniverse(U, S)
  requires {} !in S
  ensures IsCover(S, set u | u in U :: IncidentSets(S, u))
{
  var incidences := set u | u in U :: IncidentSets(S, u);
  forall s | s in S
    ensures exists incidence | incidence in incidences :: s in incidence
  {
    assert s != {};
    var u :| u in s;
    assert u in U;
    var incidence := IncidentSets(S, u);
    assert s in incidence && incidence in incidences;
  }
}

lemma incidence_cardinality_bound_setsetset<T>(S:set<set<T>>, C:set<T>, CS:set<set<set<T>>>)
  requires CS == (set x | x in C :: IncidentSets(S, x))
  ensures |CS| <= |C|
  decreases |C|
{
  if C == {} {
    assert CS == {};
  } else {
    var x :| x in C;
    var rest := C - {x};
    var restIncidences := set y | y in rest :: IncidentSets(S, y);
    incidence_cardinality_bound_setsetset(S, rest, restIncidences);
    assert C == rest + {x};
    assert CS == restIncidences + {IncidentSets(S, x)};
  }
}

lemma hitting_set_to_set_cover_forward<T>(instance:HittingSetModel<T>)
  requires HittingSetValidInstance(instance)
  ensures HittingSet(instance) ==> SetCover(HittingSetToSetCover(instance))
{
  if HittingSet(instance) {
    var U, S := instance.universe, instance.sets;
    var C :| C <= U && HittingSetCertificate(instance, C);
    assert {} !in S;
    var target := HittingSetToSetCover(instance);
    var CS := set x | x in C :: IncidentSets(S, x);

    forall s | s in target.universe
      ensures exists incidence | incidence in CS :: s in incidence
    {
      assert C * s != {};
      var x :| x in C * s;
      var incidence := IncidentSets(S, x);
      assert s in incidence && incidence in CS;
    }
    incidence_cardinality_bound_setsetset(S, C, CS);
    assert SetCoverCertificate(target, CS);
  }
}

// Choose a source representative by its incidence set.
ghost function IncidenceRepresentative<T>(U:set<T>, S:set<set<T>>, incidence:set<set<T>>) : (representative:T)
  requires SetSystemMembersWithinUniverse(U, S)
  requires exists u | u in U :: IncidentSets(S, u) == incidence
  ensures representative in U && IncidentSets(S, representative) == incidence
{
  var representative :| representative in U && IncidentSets(S, representative) == incidence;
  representative
}

// The map from selected incidences to representatives is inverted by incidence.
lemma incidence_representatives<T(!new)>(U:set<T>, S:set<set<T>>, CS:set<set<set<T>>>) returns (C:set<T>)
  requires SetSystemMembersWithinUniverse(U, S)
  requires forall incidence | incidence in CS :: exists u | u in U :: IncidentSets(S, u) == incidence
  ensures C <= U
  ensures Image_set(C, u => IncidentSets(S, u)) == CS
  ensures |C| == |CS|
{
  C := set incidence | incidence in CS :: IncidenceRepresentative(U, S, incidence);
  var encode := (u:T) => IncidentSets(S, u);

  forall u | u in C
    ensures u in U && encode(u) in CS
    ensures IncidenceRepresentative(U, S, encode(u)) == u
  {
    var incidence :| incidence in CS && IncidenceRepresentative(U, S, incidence) == u;
  }
  forall first, second | first in C && second in C && encode(first) == encode(second)
    ensures first == second
  {}
  injective_image_cardinality_set(C, encode);
  forall incidence | incidence in CS
    ensures incidence in Image_set(C, encode)
  {
    var u := IncidenceRepresentative(U, S, incidence);
    assert u in C;
  }
  assert Image_set(C, encode) == CS;
}

lemma hitting_set_to_set_cover_backward<T(!new)>(instance:HittingSetModel<T>)
  requires HittingSetValidInstance(instance)
  ensures SetCover(HittingSetToSetCover(instance)) ==> HittingSet(instance)
{
  var target := HittingSetToSetCover(instance);
  if SetCover(target) {
    var U, S := instance.universe, instance.sets;
    var CS :| CS <= target.sets && SetCoverCertificate(target, CS);
    if {} in S {
      assert CS == {};
      assert !IsCover(S, {});
    } else {
      forall incidence | incidence in CS
        ensures exists u | u in U :: IncidentSets(S, u) == incidence
      {
        assert incidence in target.sets;
      }
      var C := incidence_representatives(U, S, CS);
      forall s | s in S
        ensures s * C != {}
      {
        var incidence :| incidence in CS && s in incidence;
        var u :| u in C && IncidentSets(S, u) == incidence;
        assert u in s * C;
      }
      assert HittingSetCertificate(instance, C);
    }
  }
}
