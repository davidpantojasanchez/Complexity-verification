include "../Foundations/CollectionLaws.dfy"
include "SetSystem.dfy"
include "SetSystemRelabeling.dfy"

type HittingSetModel<T> = SetSystemModel<T>


ghost predicate HittingSet<T>(instance:HittingSetModel<T>)
  requires HittingSetValidInstance(instance)
{
  exists s:set<T> | s <= instance.universe :: HittingSetCertificate(instance, s)
}

ghost predicate HittingSetValidInstance<T>(instance:HittingSetModel<T>)
{
  SetSystemMembersWithinUniverse(instance.universe, instance.sets)
}

ghost predicate HittingSetCertificate<T>(instance:HittingSetModel<T>, hittingSet:set<T>)
{
  hittingSet <= instance.universe && HitsAllSets(instance.sets, hittingSet) && |hittingSet| <= instance.k
}

ghost predicate HitsAllSets<T>(sets:set<set<T>>, s:set<T>)
{
  forall s1 | s1 in sets :: s * s1 != {}
}

lemma hitting_set_certificate_cardinality_bound<T>(instance:HittingSetModel<T>, hittingSet:set<T>)
  requires HittingSetCertificate(instance, hittingSet)
  ensures |hittingSet| <= |instance.universe|
{
  subset_cardinality_bound_set(hittingSet, instance.universe);
}

lemma hitting_set_relabel_forward<A(!new), B(!new)>(instance:HittingSetModel<A>, f:map<A, B>)
  requires HittingSetValidInstance(instance)
  requires instance.universe <= f.Keys && InjectiveMap(f)
  requires HittingSet(instance)
  ensures HittingSet(RelabelSetSystemModel(instance, f))
{
  var certificate :| certificate <= instance.universe && HittingSetCertificate(instance, certificate);
  assert HittingSetCertificate(instance, certificate);
  var r := RelabelSetSystemModel(instance, f);
  var relabeled := ImageMap_set(certificate, f);
  image_map_cardinality_set(certificate, f);
  assert relabeled <= r.universe;
  forall member | member in r.sets
    ensures relabeled * member != {}
  {
    var original :| original in instance.sets && member == ImageMap_set(original, f);
    assert certificate * original != {};
    var element :| element in certificate * original;
    assert f[element] in relabeled * member;
  }
  assert HittingSetCertificate(r, relabeled);
}

lemma hitting_set_relabel_equivalence<A(!new), B(!new)>(instance:HittingSetModel<A>, f:map<A, B>)
  requires HittingSetValidInstance(instance)
  requires instance.universe <= f.Keys && InjectiveMap(f)
  ensures HittingSetValidInstance(RelabelSetSystemModel(instance, f))
  ensures HittingSet(instance) <==> HittingSet(RelabelSetSystemModel(instance, f))
{
  var r := RelabelSetSystemModel(instance, f);
  if HittingSet(instance) {
    hitting_set_relabel_forward(instance, f);
  }
  if HittingSet(r) {
    set_system_relabel_inverse(instance, f);
    hitting_set_relabel_forward(r, InverseMap(f));
  }
}
