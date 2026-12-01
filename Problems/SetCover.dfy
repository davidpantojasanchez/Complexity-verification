include "../Foundations/CollectionLaws.dfy"
include "SetSystem.dfy"
include "SetSystemRelabeling.dfy"

type SetCoverModel<T> = SetSystemModel<T>


// Convencion del dominio: una instancia de Set Cover solo es valida si la familia
// completa puede cubrir el universo. Por tanto, una familia que no lo cubre queda
// fuera del dominio; no representa una instancia valida negativa. SetCover decide
// si, dentro de ese dominio, existe una cobertura de cardinalidad a lo sumo k.
// k puede ser cualquier natural; no se exige una cota superior.
ghost predicate SetCover<T>(instance:SetCoverModel<T>)
  requires SetCoverValidInstance(instance)
{
  exists cover:set<set<T>> | cover <= instance.sets :: SetCoverCertificate(instance, cover)
}

ghost predicate SetCoverValidInstance<T>(instance:SetCoverModel<T>)
{
  SetCoverFamilyValid(instance.universe, instance.sets)
}

ghost predicate SetCoverFamilyValid<T>(universe:set<T>, sets:set<set<T>>)
{
  SetSystemMembersWithinUniverse(universe, sets) && IsCover(universe, sets)
}

ghost predicate SetCoverCertificate<T>(instance:SetCoverModel<T>, cover:set<set<T>>)
{
  cover <= instance.sets && IsCover(instance.universe, cover) && |cover| <= instance.k
}

ghost predicate IsCover<T>(universe:set<T>, sets:set<set<T>>)
{
  forall e | e in universe :: (exists s | s in sets :: e in s)
}

lemma set_cover_certificate_cardinality_bounds<T>(instance:SetCoverModel<T>, cover:set<set<T>>)
  requires SetCoverValidInstance(instance)
  requires SetCoverCertificate(instance, cover)
  ensures |cover| <= |instance.sets|
  ensures forall s | s in cover :: |s| <= |instance.universe|
{
  subset_cardinality_bound_set(cover, instance.sets);
  forall s | s in cover ensures |s| <= |instance.universe| {
    subset_cardinality_bound_set(s, instance.universe);
  }
}

lemma set_cover_relabel_valid<A, B>(instance:SetCoverModel<A>, f:map<A, B>)
  requires SetCoverValidInstance(instance)
  requires instance.universe <= f.Keys
  ensures SetCoverValidInstance(RelabelSetSystemModel(instance, f))
{
  var r := RelabelSetSystemModel(instance, f);
  forall e' | e' in r.universe
    ensures exists s' | s' in r.sets :: e' in s'
  {
    var e :| e in instance.universe && f[e] == e';
    var s :| s in instance.sets && e in s;
    assert ImageMap_set(s, f) in r.sets && e' in ImageMap_set(s, f);
  }
}

lemma set_cover_relabel_forward<A(!new), B(!new)>(instance:SetCoverModel<A>, f:map<A, B>)
  requires SetCoverValidInstance(instance)
  requires instance.universe <= f.Keys && InjectiveMap(f)
  requires SetCover(instance)
  ensures SetCoverValidInstance(RelabelSetSystemModel(instance, f))
  ensures SetCover(RelabelSetSystemModel(instance, f))
{
  set_cover_relabel_valid(instance, f);
  var r := RelabelSetSystemModel(instance, f);
  var cover :| cover <= instance.sets && SetCoverCertificate(instance, cover);
  var rCover := set s | s in cover :: ImageMap_set(s, f);
  assert rCover <= r.sets;
  forall e' | e' in r.universe
    ensures exists s' | s' in rCover :: e' in s'
  {
    var e :| e in instance.universe && f[e] == e';
    var s :| s in cover && e in s;
    assert ImageMap_set(s, f) in rCover && e' in ImageMap_set(s, f);
  }
  var encode := (s:set<A>) => if s <= f.Keys then ImageMap_set(s, f) else {};
  forall s1, s2 | s1 in cover && s2 in cover && encode(s1) == encode(s2)
    ensures s1 == s2
  {
    image_map_inverse_set(s1, f);
    image_map_inverse_set(s2, f);
  }
  assert rCover == Image_set(cover, encode);
  injective_image_cardinality_set(cover, encode);
  assert SetCoverCertificate(r, rCover);
}

lemma set_cover_relabel_equivalence<A(!new), B(!new)>(instance:SetCoverModel<A>, f:map<A, B>)
  requires SetCoverValidInstance(instance)
  requires instance.universe <= f.Keys && InjectiveMap(f)
  ensures SetCoverValidInstance(RelabelSetSystemModel(instance, f))
  ensures SetCover(instance) <==> SetCover(RelabelSetSystemModel(instance, f))
{
  set_cover_relabel_valid(instance, f);
  var r := RelabelSetSystemModel(instance, f);
  var inv := InverseMap(f);
  if SetCover(instance) {
    set_cover_relabel_forward(instance, f);
  }
  if SetCover(r) {
    set_system_relabel_inverse(instance, f);
    set_cover_relabel_forward(r, inv);
  }
}
