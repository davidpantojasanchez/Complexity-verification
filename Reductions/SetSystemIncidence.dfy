include "../Problems/SetSystem.dfy"

ghost function IncidentSets<T>(S:set<set<T>>, element:T) : (incidence:set<set<T>>)
  ensures incidence <= S
{ set s | s in S && element in s }

ghost function IncidenceFamily<T>(U:set<T>, S:set<set<T>>) : (family:set<set<set<T>>>)
  ensures SetSystemMembersWithinUniverse(S, family)
{ set u | u in U :: IncidentSets(S, u) }

// Different elements can have the same incidence set.
lemma incidence_cardinality_bound_setsetset<T>(S:set<set<T>>, C:set<T>, CS:set<set<set<T>>>)
  requires CS == IncidenceFamily(C, S)
  ensures |CS| <= |C|
  decreases |C|
{
  if C != {} {
    var x :| x in C;
    var rest := C - {x};
    var restIncidences := IncidenceFamily(rest, S);
    incidence_cardinality_bound_setsetset(S, rest, restIncidences);
    assert C == rest + {x};
    assert CS == restIncidences + {IncidentSets(S, x)};
  }
}
