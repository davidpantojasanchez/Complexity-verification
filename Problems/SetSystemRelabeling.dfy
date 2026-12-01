include "SetSystem.dfy"
include "../Foundations/CollectionLaws.dfy"

ghost function RelabelSetSystemModel<A, B>(instance:SetSystemModel<A>, f:map<A, B>): (r:SetSystemModel<B>)
  requires SetSystemMembersWithinUniverse(instance.universe, instance.sets)
  requires instance.universe <= f.Keys
  ensures SetSystemMembersWithinUniverse(r.universe, r.sets)
{
  var universe := ImageMap_set(instance.universe, f);
  var sets := set s | s in instance.sets :: ImageMap_set(s, f);
  assert SetSystemMembersWithinUniverse(universe, sets) by {
    forall s' | s' in sets
      ensures s' <= universe
    {
      var s :| s in instance.sets && s' == ImageMap_set(s, f);
      forall b | b in s'
        ensures b in universe
      {
        var a :| a in s && f[a] == b;
        assert a in instance.universe;
      }
    }
  }
  SetSystemModel(universe, sets, instance.k)
}

lemma set_system_relabel_inverse<A, B>(instance:SetSystemModel<A>, f:map<A, B>)
  requires SetSystemMembersWithinUniverse(instance.universe, instance.sets)
  requires instance.universe <= f.Keys && InjectiveMap(f)
  ensures RelabelSetSystemModel(instance, f).universe <= InverseMap(f).Keys
  ensures RelabelSetSystemModel(RelabelSetSystemModel(instance, f), InverseMap(f)) == instance
{
  var r := RelabelSetSystemModel(instance, f);
  var inv := InverseMap(f);
  image_map_inverse_set(instance.universe, f);
  var back := RelabelSetSystemModel(r, inv);
  forall s | s in instance.sets
    ensures s in back.sets
  {
    image_map_inverse_set(s, f);
    assert ImageMap_set(s, f) in r.sets;
  }
  forall s | s in back.sets
    ensures s in instance.sets
  {
    var relabeled :| relabeled in r.sets && s == ImageMap_set(relabeled, inv);
    var original :| original in instance.sets && relabeled == ImageMap_set(original, f);
    image_map_inverse_set(original, f);
  }
  assert back.sets == instance.sets;
}
