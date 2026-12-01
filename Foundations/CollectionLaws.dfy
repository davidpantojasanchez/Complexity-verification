
// An injective relabeling preserves the number of distinct objects.
ghost function Image_set<T(!new), R(!new)>(items:set<T>, encode:T -> R):set<R>
{ set item | item in items :: encode(item) }

lemma injective_image_cardinality_set<T(!new), R(!new)>(items:set<T>, encode:T -> R)
  requires forall first, second | first in items && second in items :: encode(first) == encode(second) ==> first == second
  ensures |Image_set(items,encode)| == |items|
  decreases |items|
{
  if items != {} {
    var item :| item in items;
    var remaining := items-{item};
    injective_image_cardinality_set(remaining,encode);
    assert Image_set(remaining,encode) == (set other | other in remaining :: encode(other));
    var image := set other | other in remaining :: encode(other);
    assert encode(item) !in image;
    assert (set other | other in items :: encode(other)) == image+{encode(item)};
  } else {
    assert (set item | item in items :: encode(item)) == {};
  }
}

// Native set difference and cardinality bounds, including sets of subsets.

lemma difference_empty_set<T>(S:set<T>, E:set<T>)
  requires E == {}
  ensures S - E == S
{}

lemma subset_cardinality_bound_set<T>(A:set<T>, B:set<T>)
  requires A <= B
  ensures |A| <= |B|
{
  if (A == {}) {
  }
  else {
    var a :| a in A && a in B;
    subset_cardinality_bound_set(A - {a}, B - {a});
  }
}

lemma subset_cardinality_bound_setset<T>(A':set<set<T>>, B:set<T>)
  requires forall A | A in A' :: A <= B
  ensures forall A | A in A' :: |A| <= |B|
{
  forall A | A in A'
    ensures |A| <= |B|
  { subset_cardinality_bound_set(A, B); }
}

// Cancel a common multiplicity component independently of enumeration order.
lemma cancellation_multiset<T>(common:multiset<T>, first:multiset<T>, second:multiset<T>)
  requires common + first == common + second
  ensures first == second
{
  forall element
    ensures first[element] == second[element]
  {
    assert (common + first)[element] == common[element] + first[element];
    assert (common + second)[element] == common[element] + second[element];
  }
}

// Native updates: preserve inclusion and value agreement after a common update.
lemma update_agreement_map<K, V>(model:map<K, V>, universe:map<K, V>, key:K, value:V)
  requires model.Keys <= universe.Keys
  requires forall entry | entry in model.Keys :: model[entry] == universe[entry]
  ensures model[key := value].Keys <= universe[key := value].Keys
  ensures forall entry {:trigger model[key := value][entry]} |
    entry in model[key := value].Keys ::
    model[key := value][entry] == universe[key := value][entry]
{}

// Bijective map relabelings and mapped sequences.

ghost predicate InjectiveMap<A, B>(f:map<A, B>)
{
  forall a, b | a in f && b in f && f[a] == f[b] :: a == b
}

ghost function {:opaque} InverseMap<A, B>(f:map<A, B>): (inv:map<B, A>)
  requires InjectiveMap(f)
  ensures inv.Keys == f.Values
  ensures InjectiveMap(inv)
  ensures inv.Values == f.Keys
  ensures forall a | a in f :: f[a] in inv && inv[f[a]] == a
  ensures forall b | b in inv :: inv[b] in f && f[inv[b]] == b
{
  var inv := map b | b in f.Values ::
    var a :| a in f && f[a] == b;
    a;
  assert inv.Values == f.Keys by {
    forall a | a in f.Keys ensures a in inv.Values {
      assert f[a] in inv && inv[f[a]] == a;
    }
  }
  inv
}

ghost function ImageMap_set<A, B>(items:set<A>, f:map<A, B>):set<B>
  requires items <= f.Keys
{
  set item | item in items :: f[item]
}

lemma image_map_cardinality_set<A(!new), B(!new)>(items:set<A>, f:map<A, B>)
  requires items <= f.Keys && InjectiveMap(f)
  ensures |ImageMap_set(items, f)| == |items|
{
  if items != {} {
    var sample :| sample in items;
    var encode := (a:A) => if a in f then f[a] else f[sample];
    assert ImageMap_set(items, f) == Image_set(items, encode);
    injective_image_cardinality_set(items, encode);
  }
}

lemma image_map_inverse_set<A, B>(items:set<A>, f:map<A, B>)
  requires items <= f.Keys && InjectiveMap(f)
  ensures ImageMap_set(items, f) <= InverseMap(f).Keys
  ensures ImageMap_set(ImageMap_set(items, f), InverseMap(f)) == items
{
  var inv := InverseMap(f);
  var img := ImageMap_set(items, f);
  forall b | b in img ensures b in inv.Keys {
    var a :| a in items && f[a] == b;
    assert b in f.Values;
  }
  forall a | a in items ensures a in ImageMap_set(img, inv) {
    assert f[a] in img && inv[f[a]] == a;
  }
  forall a | a in ImageMap_set(img, inv) ensures a in items {
    var b :| b in img && inv[b] == a;
    var a0 :| a0 in items && f[a0] == b;
    assert inv[f[a0]] == a0;
  }
}

ghost function MapSeq<A, B>(items:seq<A>, encode:A -> B): (mapped:seq<B>)
  ensures |mapped| == |items|
  ensures forall i | 0 <= i < |items| :: mapped[i] == encode(items[i])
  decreases |items|
{
  if items == [] then []
  else [encode(items[0])] + MapSeq(items[1..], encode)
}

lemma injective_map_seq_multiset<A(!new), B(!new)>(items:seq<A>, domain:set<A>, encode:A -> B)
  requires multiset(items) == multiset(domain)
  requires forall a, b | a in domain && b in domain && encode(a) == encode(b) :: a == b
  ensures multiset(MapSeq(items, encode)) == multiset(Image_set(domain, encode))
  decreases |items|
{
  if items == [] {
    assert domain == {} by {
      forall x | x in domain ensures false {
        assert multiset(domain)[x] == 1;
        assert multiset(items)[x] == 0;
      }
    }
    assert Image_set(domain, encode) == {};
  } else {
    var head := items[0];
    var tail := items[1..];
    assert items == [head] + tail;
    assert multiset(items) == multiset([head]) + multiset(tail);
    assert multiset(domain)[head] == multiset(items)[head] >= 1;
    assert head in domain;
    var rest := domain - {head};
    assert domain == rest + {head};
    assert multiset(domain) == multiset({head}) + multiset(rest);
    assert multiset([head]) == multiset({head});
    cancellation_multiset(multiset({head}), multiset(tail), multiset(rest));
    injective_map_seq_multiset(tail, rest, encode);
    var mappedTail := MapSeq(tail, encode);
    var mappedRest := Image_set(rest, encode);
    assert MapSeq(items, encode) == [encode(head)] + mappedTail;
    assert encode(head) !in mappedRest by {
      if encode(head) in mappedRest {
        var other :| other in rest && encode(other) == encode(head);
        assert other == head;
      }
    }
    assert Image_set(domain, encode) == mappedRest + {encode(head)};
    assert multiset(Image_set(domain, encode)) == multiset(mappedRest) + multiset({encode(head)});
    assert multiset(MapSeq(items, encode)) == multiset([encode(head)]) + multiset(mappedTail);
  }
}
