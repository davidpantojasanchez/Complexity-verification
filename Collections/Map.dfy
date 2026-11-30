include "../Foundations/CollectionLaws.dfy"
include "Set.dfy"
/*
Traits for immutable maps
Concrete implementations are defined in ConcreteMap.dfy.
*/

// Shared functionality between the different map traits.
trait MapFamily<K, V> {
  ghost function Model():map<K, V>
  ghost function Universe():map<K, V>

  ghost predicate Valid()
    ensures Valid() ==> Model().Keys <= Universe().Keys
    ensures Valid() ==> (forall key | key in Model().Keys :: Model()[key] == Universe()[key])

  ghost function Cardinality():nat { |Model()| }
  ghost function UCardinality():nat { |Universe()| }
  
  ghost function VolumeBound():(volume:nat)
    ensures Cardinality() <= volume
  ghost function UVolumeBound():(volume:nat)
    ensures UCardinality() <= volume

  ghost function EntryWidth(bits:nat):(width:nat)
    requires 1 <= bits
    ensures 1 <= width
  { MapEntryWidth(bits) }

  ghost function Keys():set<K> { Model().Keys }
  ghost function Values():set<V> { Model().Values }

  ghost predicate DefaultUniverse() {
    Valid() && Model() == Universe()
  }

  ghost predicate Within(reference:MapFamily<K, V>) {
    Valid() && reference.Valid() &&
    Model().Keys <= reference.Model().Keys &&
    (forall key | key in Model().Keys :: Model()[key] == reference.Model()[key]) &&
    Universe().Keys <= reference.Universe().Keys &&
    (forall key | key in Universe().Keys :: Universe()[key] == reference.Universe()[key])
  }

  ghost function CombinedTraversalWork(other:MapFamily<K, V>):nat { VolumeBound() + other.VolumeBound() + 1 }
  ghost function TraversalWork():nat { VolumeBound() + 1 }

  lemma within_transitive(middle:MapFamily<K, V>, reference:MapFamily<K, V>)
    requires Within(middle)
    requires middle.Within(reference)
    ensures Within(reference)
  {}

  // Bounding lemmas

  lemma entry_width_monotonic(bits:nat, bound:nat)
    requires 1 <= bits <= bound
    ensures EntryWidth(bits) <= EntryWidth(bound)
  {}
}


trait Map<T0(==), T1(==)> extends MapFamily<T0, T1> {
  function ExecutableModel():map<T0, T1>
  ghost function {:opaque} Model():map<T0, T1> { ExecutableModel() }
  ghost function Universe():map<T0, T1>

  ghost predicate Valid()
    ensures Valid() ==> Model().Keys <= Universe().Keys
    ensures Valid() ==> (forall key | key in Model().Keys :: Model()[key] == Universe()[key])
  {
    Model().Keys <= Universe().Keys &&
    (forall key | key in Model().Keys :: Model()[key] == Universe()[key]) &&
    Cardinality() <= UCardinality() &&
    VolumeBound() <= UVolumeBound()
  }

  ghost function VolumeBound():(volume:nat)
    ensures Cardinality() <= volume
  { Cardinality() }
  ghost function UVolumeBound():(volume:nat)
    ensures UCardinality() <= volume
  { UCardinality() }

  ghost function Size(keyWeight:T0 -> nat, valueWeight:T1 -> nat):(size:nat)
    ensures 1+Cardinality() <= size
    ensures size <= SizeBound(keyWeight, valueWeight) <= 4*NatPower(size+1, 2)
  {
    representation_bound_map(Model(), keyWeight, valueWeight);
    size_properties_map(Model(), keyWeight, valueWeight);
    Size_map(Model(), keyWeight, valueWeight)
  }

  ghost function SizeBound(keyWeight:T0 -> nat, valueWeight:T1 -> nat):(size:nat)
    ensures size == RepresentationSizeBound(VolumeBound(), EntryWidth(LeafBits(keyWeight, valueWeight)))
    ensures 1 + 3*VolumeBound() <= size
    ensures VolumeBound() <= size && LeafBits(keyWeight, valueWeight) <= size
    ensures Cardinality() <= size
    ensures 1 <= size
    ensures Valid() ==> size <= USizeBound(keyWeight, valueWeight)
  {
    var size := RepresentationSizeBound(VolumeBound(), EntryWidth(LeafBits(keyWeight, valueWeight)));
    nonnegative_product_monotonic(VolumeBound(), 3, VolumeBound(), EntryWidth(LeafBits(keyWeight, valueWeight)));
    assert Valid() ==> size <= USizeBound(keyWeight, valueWeight) by {
      if Valid() {
        representation_size_bound_monotonic(VolumeBound(), EntryWidth(LeafBits(keyWeight, valueWeight)),
          UVolumeBound(), EntryWidth(ULeafBits(keyWeight, valueWeight)));
      }
    }
    assert size == RepresentationSizeBound_map(Model(), keyWeight, valueWeight);
    size
  }

  ghost function USizeBound(keyWeight:T0 -> nat, valueWeight:T1 -> nat):(size:nat)
    ensures size == RepresentationSizeBound(UVolumeBound(), EntryWidth(ULeafBits(keyWeight, valueWeight)))
    ensures 1 + 3*UVolumeBound() <= size
    ensures UVolumeBound() <= size && ULeafBits(keyWeight, valueWeight) <= size
    ensures UCardinality() <= size
    ensures 1 <= size
  {
    var size := RepresentationSizeBound(UVolumeBound(), EntryWidth(ULeafBits(keyWeight, valueWeight)));
    nonnegative_product_monotonic(UVolumeBound(), 3, UVolumeBound(), EntryWidth(ULeafBits(keyWeight, valueWeight)));
    assert size == RepresentationSizeBound_map(Universe(), keyWeight, valueWeight);
    size
  }

  ghost function LeafBits(keyWeight:T0 -> nat, valueWeight:T1 -> nat):(bits:nat)
    ensures 1 <= bits
    ensures Valid() ==> bits <= ULeafBits(keyWeight, valueWeight)
  {
    representation_submap_map(Model(), Universe(), keyWeight, valueWeight, Valid());
    MaxLeafBits_map(Model(), keyWeight, valueWeight)
  }
  ghost function ULeafBits(keyWeight:T0 -> nat, valueWeight:T1 -> nat):(bits:nat)
    ensures 1 <= bits
  { MaxLeafBits_map(Universe(), keyWeight, valueWeight) }

  ghost function Cost(work:nat, context:MapContext<T0,T1>, operandSize:nat := 0):(cost:nat)
    ensures
      (work <= context.bound+1 && SizeBound(context.keyWeight, context.valueWeight) <= context.bound && operandSize <= context.bound)
      ==> (cost <= BudgetOperation(context.bound))
  {
    var size := Size(context.keyWeight, context.valueWeight);
    collection_step_bound(work, size, operandSize, context.bound);
    CostRepresentation(work, size, operandSize)
  }

  method Equal(other:Map<T0, T1>, ghost counter_in:nat, ghost context:MapContext<T0,T1>)
      returns (equal:bool, ghost counter_out:nat)
    requires Valid() && other.Valid()
    ensures equal == (Model() == other.Model())
    ensures counter_out == counter_in + Cost(CombinedTraversalWork(other), context,
      other.Size(context.keyWeight, context.valueWeight))

  method Get(key:T0, ghost counter_in:nat, ghost context:MapContext<T0,T1>) returns (value:T1, ghost counter_out:nat)
    requires Valid()
    requires key in Model().Keys
    ensures value == Model()[key]
    ensures context.valueWeight(value) <= SizeBound(context.keyWeight, context.valueWeight)
    ensures counter_out == counter_in + Cost(TraversalWork(), context,
      context.keyWeight(key))


  method Insert(key:T0, value:T1, ghost counter_in:nat, ghost context:MapContext<T0,T1>) returns (result:Map<T0, T1>, ghost counter_out:nat)
    requires Valid()
    ensures result.Valid()
    ensures result.Cardinality() <= Cardinality() + 1
    ensures result.Model() == Model()[key := value]
    ensures result.Universe() == Universe()[key := value]
    ensures result.Keys() == Keys() + {key}
    ensures result.ULeafBits(context.keyWeight, context.valueWeight) <= MaxLeafWeight(ULeafBits(context.keyWeight, context.valueWeight),
        MaxLeafWeight(context.keyWeight(key), context.valueWeight(value)))
    ensures counter_out == counter_in + Cost(TraversalWork(), context,
      context.keyWeight(key) + context.valueWeight(value))


  method Remove(key:T0, ghost counter_in:nat, ghost context:MapContext<T0,T1>) returns (result:Map<T0, T1>, ghost counter_out:nat)
    requires Valid()
    ensures result.Valid()
    ensures if key in Keys()
            then result.Cardinality() == Cardinality() - 1
            else result.Cardinality() == Cardinality()
    ensures result.Model() == Model() - {key}
    ensures result.Universe() == Universe()
    ensures result.Keys() == Keys() - {key}
    ensures result.SizeBound(context.keyWeight, context.valueWeight) <= SizeBound(context.keyWeight, context.valueWeight)
    ensures result.USizeBound(context.keyWeight, context.valueWeight) == USizeBound(context.keyWeight, context.valueWeight)
    ensures counter_out == counter_in + Cost(TraversalWork(), context,
      context.keyWeight(key))


  method PickKey(ghost counter_in:nat, ghost context:MapContext<T0,T1>) returns (key:T0, ghost counter_out:nat)
    requires Model() != map[]
    requires Valid()
    ensures key in Model().Keys
    ensures key in Universe().Keys
    ensures context.keyWeight(key) <= SizeBound(context.keyWeight, context.valueWeight)
    ensures context.keyWeight(key) <= LeafBits(context.keyWeight, context.valueWeight)
    ensures counter_out == counter_in + Cost(1, context)

  method Count(ghost counter_in:nat, ghost context:MapContext<T0,T1>) returns (cardinality:nat, ghost counter_out:nat)
    requires Valid()
    ensures cardinality == Cardinality()
    ensures counter_out == counter_in + Cost(1, context)

  method ContainsKey(key:T0, ghost counter_in:nat, ghost context:MapContext<T0,T1>) returns (contains:bool, ghost counter_out:nat)
    requires Valid()
    ensures contains == (key in Model().Keys)
    ensures counter_out == counter_in + Cost(TraversalWork(), context,
      context.keyWeight(key))

  method IsEmpty(ghost counter_in:nat, ghost context:MapContext<T0,T1>) returns (empty:bool, ghost counter_out:nat)
    requires Valid()
    ensures empty == (Model() == map[])
    ensures counter_out == counter_in + Cost(1, context)

  method Copy(ghost counter_in:nat, ghost context:MapContext<T0,T1>) returns (result:Map<T0, T1>, ghost counter_out:nat)
    requires Valid()
    ensures result.Valid()
    ensures result.Model() == Model()
    ensures result.Universe() == Model()
    ensures result.SizeBound(context.keyWeight, context.valueWeight) == SizeBound(context.keyWeight, context.valueWeight) && result.USizeBound(context.keyWeight,
        context.valueWeight) == SizeBound(context.keyWeight, context.valueWeight)
    ensures counter_out == counter_in + Cost(TraversalWork(), context)

  // Bounding lemmas

  lemma u_leaf_bits_bound(bits:nat, keyWeight:T0 -> nat, valueWeight:T1 -> nat)
    requires 1 <= bits
    requires forall item | item in Universe() :: keyWeight(item) <= bits && valueWeight(Universe()[item]) <= bits
    ensures ULeafBits(keyWeight, valueWeight) <= bits
  {
    max_leaf_bits_bound_map(Universe(), keyWeight, valueWeight, bits);
  }

  lemma u_size_bound(volume:nat, bits:nat, keyWeight:T0 -> nat, valueWeight:T1 -> nat)
    requires UVolumeBound() <= volume && ULeafBits(keyWeight, valueWeight) <= bits && 1 <= bits
    ensures USizeBound(keyWeight, valueWeight) <= RepresentationSizeBound(volume, EntryWidth(bits))
  {
    representation_size_bound_monotonic(UVolumeBound(), EntryWidth(ULeafBits(keyWeight, valueWeight)), volume, EntryWidth(bits));
  }

  lemma within_bound(U:Map<T0, T1>, context:MapContext<T0,T1>)
    requires Within(U)
    ensures Model().Keys <= U.Model().Keys
    ensures forall key | key in Model().Keys :: Model()[key] == U.Model()[key]
    ensures Universe().Keys <= U.Universe().Keys
    ensures forall key | key in Universe().Keys :: Universe()[key] == U.Universe()[key]
    ensures Cardinality() <= U.Cardinality() && UCardinality() <= U.UCardinality()
    ensures VolumeBound() <= U.VolumeBound() && UVolumeBound() <= U.UVolumeBound()
    ensures SizeBound(context.keyWeight, context.valueWeight) <= U.SizeBound(context.keyWeight, context.valueWeight)
    ensures USizeBound(context.keyWeight, context.valueWeight) <= U.USizeBound(context.keyWeight, context.valueWeight)
    ensures LeafBits(context.keyWeight, context.valueWeight) <= U.LeafBits(context.keyWeight, context.valueWeight)
    ensures ULeafBits(context.keyWeight, context.valueWeight) <= U.ULeafBits(context.keyWeight, context.valueWeight)
    ensures U.DefaultUniverse() ==> (UCardinality() <= U.Cardinality() && UVolumeBound() <= U.VolumeBound() &&
      USizeBound(context.keyWeight, context.valueWeight) <= U.SizeBound(context.keyWeight, context.valueWeight) &&
      ULeafBits(context.keyWeight, context.valueWeight) <= U.LeafBits(context.keyWeight, context.valueWeight))
  {
    representation_submap_map(Model(), U.Model(), context.keyWeight, context.valueWeight);
    representation_submap_map(Universe(), U.Universe(), context.keyWeight, context.valueWeight);
    subset_cardinality_bound_set(Model().Keys, U.Model().Keys);
    subset_cardinality_bound_set(Universe().Keys, U.Universe().Keys);
  }
}


// Maps whose keys are maps
trait Map_Map_T<T0(==), T1(==), T2(==)> extends MapFamily<map<T0, T1>, T2> {
  function ExecutableModel():map<map<T0, T1>, T2>
  ghost function {:opaque} Model():map<map<T0, T1>, T2> { ExecutableModel() }
  ghost function Universe():map<map<T0, T1>, T2>

  ghost predicate Valid()
    ensures Valid() ==> Model().Keys <= Universe().Keys
    ensures Valid() ==> (forall key | key in Model().Keys :: Model()[key] == Universe()[key])
  {
    Model().Keys <= Universe().Keys &&
    (forall key | key in Model().Keys :: Model()[key] == Universe()[key]) &&
    Cardinality() <= UCardinality() &&
    CardinalityKeys() <= UCardinalityKeys() &&
    VolumeBound() <= UVolumeBound() &&
    VolumeBoundKeys() <= UVolumeBoundKeys()
  }

  ghost function CardinalityKeys():nat { MaxCardinality_map(Model().Keys) }
  ghost function {:opaque} UCardinalityKeys():nat { MaxCardinality_map(Universe().Keys) }

  ghost function VolumeBound():(volume:nat)
    ensures Cardinality() <= volume
  { Cardinality() * (1 + CardinalityKeys()) }
  ghost function UVolumeBound():(volume:nat)
    ensures UCardinality() <= volume
  { UCardinality() * (1 + UCardinalityKeys()) }
  ghost function VolumeBoundKeys():nat { CardinalityKeys() }
  ghost function UVolumeBoundKeys():nat { UCardinalityKeys() }

  ghost function Size(keyWeight:T0 -> nat, innerValueWeight:T1 -> nat, valueWeight:T2 -> nat):(size:nat)
    ensures 1+Cardinality() <= size
    ensures size <= SizeBound(keyWeight, innerValueWeight, valueWeight) <= 7*NatPower(size+1, 3)
  {
    representation_bound_map_map_t(Model(), keyWeight, innerValueWeight, valueWeight);
    size_properties_map(Model(), key => Size_map(key, keyWeight, innerValueWeight), valueWeight);
    Size_map(Model(), key => Size_map(key, keyWeight, innerValueWeight), valueWeight)
  }

  ghost function {:opaque} SizeBound(keyWeight:T0 -> nat, innerValueWeight:T1 -> nat, valueWeight:T2 -> nat):(size:nat)
    ensures size == RepresentationSizeBound(VolumeBound(), EntryWidth(LeafBits(keyWeight, innerValueWeight, valueWeight)))
    ensures size == RepresentationSizeBound_map_map_t(Model(), keyWeight, innerValueWeight, valueWeight)
    ensures 1 + 3*VolumeBound() <= size
    ensures VolumeBound() <= size && LeafBits(keyWeight, innerValueWeight, valueWeight) <= size
    ensures Cardinality() <= size && CardinalityKeys() <= size
    ensures VolumeBoundKeys() <= size
    ensures 1 <= size
    ensures Valid() ==> size <= USizeBound(keyWeight, innerValueWeight, valueWeight)
  {
    var size := RepresentationSizeBound(VolumeBound(), EntryWidth(LeafBits(keyWeight, innerValueWeight, valueWeight)));
    nonnegative_product_monotonic(VolumeBound(), 3, VolumeBound(), EntryWidth(LeafBits(keyWeight, innerValueWeight, valueWeight)));
    assert Valid() ==> size <= USizeBound(keyWeight, innerValueWeight, valueWeight) by {
      if Valid() {
        representation_size_bound_monotonic(VolumeBound(), EntryWidth(LeafBits(keyWeight, innerValueWeight, valueWeight)),
          UVolumeBound(), EntryWidth(ULeafBits(keyWeight, innerValueWeight, valueWeight)));
      }
    }
    assert size == RepresentationSizeBound_map_map_t(Model(), keyWeight, innerValueWeight, valueWeight);
    size
  }

  ghost function {:opaque} USizeBound(keyWeight:T0 -> nat, innerValueWeight:T1 -> nat, valueWeight:T2 -> nat):(size:nat)
    ensures size == RepresentationSizeBound(UVolumeBound(), EntryWidth(ULeafBits(keyWeight, innerValueWeight, valueWeight)))
    ensures size == RepresentationSizeBound_map_map_t(Universe(), keyWeight, innerValueWeight, valueWeight)
    ensures 1 + 3*UVolumeBound() <= size
    ensures UVolumeBound() <= size && ULeafBits(keyWeight, innerValueWeight, valueWeight) <= size
    ensures UCardinality() <= size && UCardinalityKeys() <= size
    ensures UVolumeBoundKeys() <= size
    ensures 1 <= size
  {
    var size := RepresentationSizeBound(UVolumeBound(), EntryWidth(ULeafBits(keyWeight, innerValueWeight, valueWeight)));
    nonnegative_product_monotonic(UVolumeBound(), 3, UVolumeBound(), EntryWidth(ULeafBits(keyWeight, innerValueWeight, valueWeight)));
    reveal UCardinalityKeys();
    assert size == RepresentationSizeBound_map_map_t(Universe(), keyWeight, innerValueWeight, valueWeight);
    size
  }

  ghost function LeafBits(keyWeight:T0 -> nat, innerValueWeight:T1 -> nat, valueWeight:T2 -> nat):(bits:nat)
    ensures 1 <= bits
    ensures Valid() ==> bits <= ULeafBits(keyWeight, innerValueWeight, valueWeight)
  {
    representation_submap_map_map_t(Model(), Universe(), keyWeight, innerValueWeight, valueWeight, Valid());
    MaxLeafBits_map_map_t(Model(), keyWeight, innerValueWeight, valueWeight)
  }
  ghost function ULeafBits(keyWeight:T0 -> nat, innerValueWeight:T1 -> nat, valueWeight:T2 -> nat):(bits:nat)
    ensures 1 <= bits
  { MaxLeafBits_map_map_t(Universe(), keyWeight, innerValueWeight, valueWeight) }

  ghost function Cost(work:nat, context:NestedMapContext<T0,T1,T2>, operandSize:nat := 0):(cost:nat)
    ensures
      (work <= context.bound+1 && SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) <= context.bound && operandSize <= context.bound)
      ==> (cost <= BudgetOperation(context.bound))
  {
    var size := Size(context.keyWeight, context.innerValueWeight, context.valueWeight);
    collection_step_bound(work, size, operandSize, context.bound);
    CostRepresentation(work, size, operandSize)
  }

  method Equal(other:Map_Map_T<T0, T1, T2>, ghost counter_in:nat, ghost context:NestedMapContext<T0,T1,T2>)
      returns (equal:bool, ghost counter_out:nat)
    requires Valid() && other.Valid()
    ensures equal == (Model() == other.Model())
    ensures counter_out == counter_in + Cost(CombinedTraversalWork(other), context,
      other.Size(context.keyWeight, context.innerValueWeight, context.valueWeight))

  method Get(key:Map<T0, T1>, ghost counter_in:nat, ghost context:NestedMapContext<T0,T1,T2>) returns (value:T2, ghost counter_out:nat)
    requires Valid()
    requires key.Model() in Model().Keys
    ensures value == Model()[key.Model()]
    ensures context.valueWeight(value) <= SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight)
    ensures counter_out == counter_in + Cost(TraversalWork(), context,
      key.Size(context.keyWeight, context.innerValueWeight))


  method Insert(key:Map<T0, T1>, value:T2, ghost counter_in:nat, ghost context:NestedMapContext<T0,T1,T2>)
      returns (result:Map_Map_T<T0, T1, T2>, ghost counter_out:nat)
    requires Valid()
    ensures result.Valid()
    ensures result.Cardinality() <= Cardinality() + 1
    ensures result.UCardinalityKeys() == (if key.Cardinality() <= UCardinalityKeys() then UCardinalityKeys() else key.Cardinality())
    ensures result.Model() == Model()[key.Model() := value]
    ensures result.Universe() == Universe()[key.Model() := value]
    ensures result.Keys() == Keys() + {key.Model()}
    ensures result.ULeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight) <=
          MaxLeafWeight(ULeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight),
            MaxLeafWeight(key.LeafBits(context.keyWeight, context.innerValueWeight), context.valueWeight(value)))
    ensures counter_out == counter_in + Cost(TraversalWork(), context,
      key.Size(context.keyWeight, context.innerValueWeight) + context.valueWeight(value))


  method Remove(key:Map<T0, T1>, ghost counter_in:nat, ghost context:NestedMapContext<T0,T1,T2>)
      returns (result:Map_Map_T<T0, T1, T2>, ghost counter_out:nat)
    requires Valid()
    ensures result.Valid()
    ensures result.UCardinalityKeys() == UCardinalityKeys()
    ensures if key.Model() in Keys()
            then result.Cardinality() == Cardinality() - 1
            else result.Cardinality() == Cardinality()
    ensures result.Model() == Model() - {key.Model()}
    ensures result.Universe() == Universe()
    ensures result.Keys() == Keys() - {key.Model()}
    ensures result.SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) <= SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight)
    ensures result.USizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) == USizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight)
    ensures counter_out == counter_in + Cost(TraversalWork(), context,
      key.Size(context.keyWeight, context.innerValueWeight))


  method PickKey(ghost counter_in:nat, ghost context:NestedMapContext<T0,T1,T2>) returns (key:Map<T0, T1>, ghost counter_out:nat)
    requires Model() != map[]
    requires Valid()
    ensures key.Valid()
    ensures key.VolumeBound() <= UCardinalityKeys()
    ensures key.UVolumeBound() <= UCardinalityKeys()
    ensures key.Model() in Model().Keys
    ensures key.Universe() == key.Model()
    ensures key.USizeBound(context.keyWeight, context.innerValueWeight) == key.SizeBound(context.keyWeight, context.innerValueWeight)
    ensures key.SizeBound(context.keyWeight, context.innerValueWeight) <= SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight)
    ensures key.ULeafBits(context.keyWeight, context.innerValueWeight) <= LeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight)
    ensures counter_out == counter_in + Cost(key.TraversalWork(), context)

  method Count(ghost counter_in:nat, ghost context:NestedMapContext<T0,T1,T2>) returns (cardinality:nat, ghost counter_out:nat)
    requires Valid()
    ensures cardinality == Cardinality()
    ensures counter_out == counter_in + Cost(1, context)

  method ContainsKey(key:Map<T0, T1>, ghost counter_in:nat, ghost context:NestedMapContext<T0,T1,T2>) returns (contains:bool, ghost counter_out:nat)
    requires Valid()
    ensures contains == (key.Model() in Model().Keys)
    ensures counter_out == counter_in + Cost(TraversalWork(), context,
      key.Size(context.keyWeight, context.innerValueWeight))

  method IsEmpty(ghost counter_in:nat, ghost context:NestedMapContext<T0,T1,T2>) returns (empty:bool, ghost counter_out:nat)
    requires Valid()
    ensures empty == (Model() == map[])
    ensures counter_out == counter_in + Cost(1, context)

  method Copy(ghost counter_in:nat, ghost context:NestedMapContext<T0,T1,T2>) returns (result:Map_Map_T<T0, T1, T2>, ghost counter_out:nat)
    requires Valid()
    ensures result.Valid()
    ensures result.UCardinalityKeys() == CardinalityKeys()
    ensures result.UCardinalityKeys() <= UCardinalityKeys()
    ensures result.Model() == Model()
    ensures result.Universe() == Model()
    ensures result.SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) == SizeBound(context.keyWeight, context.innerValueWeight,
        context.valueWeight) && result.USizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) == SizeBound(context.keyWeight,
        context.innerValueWeight, context.valueWeight)
    ensures counter_out == counter_in + Cost(TraversalWork(), context)

  // Bounding lemmas

  lemma u_leaf_bits_bound(bits:nat, keyWeight:T0 -> nat, innerValueWeight:T1 -> nat, valueWeight:T2 -> nat)
    requires 1 <= bits
    requires forall item | item in Universe() :: (child => MaxLeafBits_map(child, keyWeight, innerValueWeight))(item) <= bits && valueWeight(Universe()[item]) <= bits
    ensures ULeafBits(keyWeight, innerValueWeight, valueWeight) <= bits
  {
    max_leaf_bits_bound_map(Universe(), child => MaxLeafBits_map(child, keyWeight, innerValueWeight), valueWeight, bits);
  }

  lemma u_size_bound(volume:nat, bits:nat, keyWeight:T0 -> nat, innerValueWeight:T1 -> nat, valueWeight:T2 -> nat)
    requires UVolumeBound() <= volume && ULeafBits(keyWeight, innerValueWeight, valueWeight) <= bits && 1 <= bits
    ensures USizeBound(keyWeight, innerValueWeight, valueWeight) <= RepresentationSizeBound(volume, EntryWidth(bits))
  {
    representation_size_bound_monotonic(UVolumeBound(), EntryWidth(ULeafBits(keyWeight, innerValueWeight, valueWeight)), volume, EntryWidth(bits));
  }
  
  lemma {:isolate_assertions} within_bound(U:Map_Map_T<T0, T1, T2>, context:NestedMapContext<T0,T1,T2>)
    requires Within(U)
    ensures Model().Keys <= U.Model().Keys
    ensures forall key | key in Model().Keys :: Model()[key] == U.Model()[key]
    ensures Universe().Keys <= U.Universe().Keys
    ensures forall key | key in Universe().Keys :: Universe()[key] == U.Universe()[key]
    ensures Cardinality() <= U.Cardinality() && UCardinality() <= U.UCardinality()
    ensures CardinalityKeys() <= U.CardinalityKeys() && UCardinalityKeys() <= U.UCardinalityKeys()
    ensures VolumeBound() <= U.VolumeBound() && UVolumeBound() <= U.UVolumeBound()
    ensures VolumeBoundKeys() <= U.VolumeBoundKeys() && UVolumeBoundKeys() <= U.UVolumeBoundKeys()
    ensures SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) <=
      U.SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight)
    ensures USizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) <=
      U.USizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight)
    ensures LeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight) <=
      U.LeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight)
    ensures ULeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight) <=
      U.ULeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight)
    ensures U.DefaultUniverse() ==> (UCardinality() <= U.Cardinality() && UCardinalityKeys() <= U.CardinalityKeys() &&
      UVolumeBound() <= U.VolumeBound() && UVolumeBoundKeys() <= U.VolumeBoundKeys() &&
      USizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) <=
        U.SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) &&
      ULeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight) <=
        U.LeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight))
  {
    assert Cardinality() <= U.Cardinality() && CardinalityKeys() <= U.CardinalityKeys() by {
      subset_cardinality_bound_set(Model().Keys, U.Model().Keys);
      max_by_monotonic(Model().Keys, U.Model().Keys, item => |item|);
    }
    assert VolumeBound() <= U.VolumeBound() by {
      nonnegative_product_monotonic(Cardinality(), 1 + CardinalityKeys(), U.Cardinality(), 1 + U.CardinalityKeys());
    }
    assert UCardinality() <= U.UCardinality() && UCardinalityKeys() <= U.UCardinalityKeys() by {
      reveal UCardinalityKeys(), U.UCardinalityKeys();
      subset_cardinality_bound_set(Universe().Keys, U.Universe().Keys);
      max_by_monotonic(Universe().Keys, U.Universe().Keys, item => |item|);
    }
    assert UVolumeBound() <= U.UVolumeBound() by {
      nonnegative_product_monotonic(UCardinality(), 1 + UCardinalityKeys(), U.UCardinality(), 1 + U.UCardinalityKeys());
    }
    assert SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) <=
        U.SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) &&
      LeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight) <=
        U.LeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight) by {
      representation_submap_map_map_t(Model(), U.Model(), context.keyWeight, context.innerValueWeight, context.valueWeight);
    }
    assert USizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) <=
        U.USizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) &&
      ULeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight) <=
        U.ULeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight) by {
      representation_submap_map_map_t(Universe(), U.Universe(), context.keyWeight, context.innerValueWeight, context.valueWeight);
    }
    if U.DefaultUniverse() {
      assert U.UCardinalityKeys() == U.CardinalityKeys() by { reveal U.UCardinalityKeys(); }
      assert U.USizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) ==
        U.SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight);
    }
  }

  lemma u_volume_bound(count:nat, key:nat)
    requires UCardinality() <= count && UCardinalityKeys() <= key
    ensures UVolumeBound() <= count * (1 + key)
  {
    nonnegative_product_monotonic(UCardinality(), 1 + UCardinalityKeys(), count, 1 + key);
  }

  lemma u_cardinality_keys_bound(bound:nat)
    requires forall key | key in Universe().Keys :: |key| <= bound
    ensures UCardinalityKeys() <= bound
  {
    reveal UCardinalityKeys();
    max_by_bound(Universe().Keys, bound, item => |item|);
  }
}


// Maps whose keys are sets
trait Map_Set_T<K(==), V(==)> extends MapFamily<set<K>, V> {
  function ExecutableModel():map<set<K>, V>
  ghost function {:opaque} Model():map<set<K>, V> { ExecutableModel() }
  ghost function Universe():map<set<K>, V>

  ghost predicate Valid()
    ensures Valid() ==> Model().Keys <= Universe().Keys
    ensures Valid() ==> (forall key | key in Model().Keys :: Model()[key] == Universe()[key])
  {
    Model().Keys <= Universe().Keys &&
    (forall key | key in Model().Keys :: Model()[key] == Universe()[key]) &&
    Cardinality() <= UCardinality() &&
    CardinalityKeys() <= UCardinalityKeys() &&
    VolumeBound() <= UVolumeBound() &&
    VolumeBoundKeys() <= UVolumeBoundKeys()
  }

  ghost function CardinalityKeys():nat { MaxCardinality_set(Model().Keys) }
  ghost function {:opaque} UCardinalityKeys():nat { MaxCardinality_set(Universe().Keys) }

  ghost function VolumeBound():(volume:nat)
    ensures Cardinality() <= volume
  { Cardinality() * (1 + CardinalityKeys()) }
  ghost function UVolumeBound():(volume:nat)
    ensures UCardinality() <= volume
  { UCardinality() * (1 + UCardinalityKeys()) }
  ghost function VolumeBoundKeys():nat { CardinalityKeys() }
  ghost function UVolumeBoundKeys():nat { UCardinalityKeys() }

  ghost function Size(keyWeight:K -> nat, valueWeight:V -> nat):(size:nat)
    ensures 1+Cardinality() <= size
    ensures size <= SizeBound(keyWeight, valueWeight) <= 7*NatPower(size+1, 3)
  {
    representation_bound_map_set_t(Model(), keyWeight, valueWeight);
    size_properties_map(Model(), key => Size_set(key, keyWeight), valueWeight);
    Size_map(Model(), key => Size_set(key, keyWeight), valueWeight)
  }

  ghost function {:opaque} SizeBound(keyWeight:K -> nat, valueWeight:V -> nat):(size:nat)
    ensures size == RepresentationSizeBound(VolumeBound(), EntryWidth(LeafBits(keyWeight, valueWeight)))
    ensures size == RepresentationSizeBound_map_set_t(Model(), keyWeight, valueWeight)
    ensures 1 + 3*VolumeBound() <= size
    ensures VolumeBound() <= size && LeafBits(keyWeight, valueWeight) <= size
    ensures Cardinality() <= size && CardinalityKeys() <= size
    ensures VolumeBoundKeys() <= size
    ensures 1 <= size
    ensures Valid() ==> size <= USizeBound(keyWeight, valueWeight)
  {
    var size := RepresentationSizeBound(VolumeBound(), EntryWidth(LeafBits(keyWeight, valueWeight)));
    nonnegative_product_monotonic(VolumeBound(), 3, VolumeBound(), EntryWidth(LeafBits(keyWeight, valueWeight)));
    assert Valid() ==> size <= USizeBound(keyWeight, valueWeight) by {
      if Valid() {
        representation_size_bound_monotonic(VolumeBound(), EntryWidth(LeafBits(keyWeight, valueWeight)),
          UVolumeBound(), EntryWidth(ULeafBits(keyWeight, valueWeight)));
      }
    }
    assert size == RepresentationSizeBound_map_set_t(Model(), keyWeight, valueWeight);
    size
  }

  ghost function {:opaque} USizeBound(keyWeight:K -> nat, valueWeight:V -> nat):(size:nat)
    ensures size == RepresentationSizeBound(UVolumeBound(), EntryWidth(ULeafBits(keyWeight, valueWeight)))
    ensures size == RepresentationSizeBound_map_set_t(Universe(), keyWeight, valueWeight)
    ensures 1 + 3*UVolumeBound() <= size
    ensures UVolumeBound() <= size && ULeafBits(keyWeight, valueWeight) <= size
    ensures UCardinality() <= size && UCardinalityKeys() <= size
    ensures UVolumeBoundKeys() <= size
    ensures 1 <= size
  {
    var size := RepresentationSizeBound(UVolumeBound(), EntryWidth(ULeafBits(keyWeight, valueWeight)));
    nonnegative_product_monotonic(UVolumeBound(), 3, UVolumeBound(), EntryWidth(ULeafBits(keyWeight, valueWeight)));
    reveal UCardinalityKeys();
    assert size == RepresentationSizeBound_map_set_t(Universe(), keyWeight, valueWeight);
    size
  }

  ghost function LeafBits(keyWeight:K -> nat, valueWeight:V -> nat):(bits:nat)
    ensures 1 <= bits
    ensures Valid() ==> bits <= ULeafBits(keyWeight, valueWeight)
  {
    representation_submap_map_set_t(Model(), Universe(), keyWeight, valueWeight, Valid());
    MaxLeafBits_map_set_t(Model(), keyWeight, valueWeight)
  }
  ghost function ULeafBits(keyWeight:K -> nat, valueWeight:V -> nat):(bits:nat)
    ensures 1 <= bits
  { MaxLeafBits_map_set_t(Universe(), keyWeight, valueWeight) }

  ghost function Cost(work:nat, context:MapContext<K,V>, operandSize:nat := 0):(cost:nat)
    ensures
      (work <= context.bound+1 && SizeBound(context.keyWeight, context.valueWeight) <= context.bound && operandSize <= context.bound)
      ==> (cost <= BudgetOperation(context.bound))
  {
    var size := Size(context.keyWeight, context.valueWeight);
    collection_step_bound(work, size, operandSize, context.bound);
    CostRepresentation(work, size, operandSize)
  }

  method Equal(other:Map_Set_T<K, V>, ghost counter_in:nat, ghost context:MapContext<K,V>)
      returns (equal:bool, ghost counter_out:nat)
    requires Valid() && other.Valid()
    ensures equal == (Model() == other.Model())
    ensures counter_out == counter_in + Cost(CombinedTraversalWork(other), context,
      other.Size(context.keyWeight, context.valueWeight))

  method Get(key:Set<K>, ghost counter_in:nat, ghost context:MapContext<K,V>) returns (value:V, ghost counter_out:nat)
    requires Valid()
    requires key.Model() in Model().Keys
    ensures value == Model()[key.Model()]
    ensures context.valueWeight(value) <= SizeBound(context.keyWeight, context.valueWeight)
    ensures counter_out == counter_in + Cost(TraversalWork(), context,
      key.Size(context.keyWeight))


  method ContainsKey(key:Set<K>, ghost counter_in:nat, ghost context:MapContext<K,V>) returns (contains:bool, ghost counter_out:nat)
    requires Valid()
    ensures contains == (key.Model() in Model().Keys)
    ensures counter_out == counter_in + Cost(TraversalWork(), context,
      key.Size(context.keyWeight))

  method Insert(key:Set<K>, value:V, ghost counter_in:nat, ghost context:MapContext<K,V>) returns (result:Map_Set_T<K, V>, ghost counter_out:nat)
    requires Valid()
    ensures result.Valid()
    ensures result.Cardinality() <= Cardinality() + 1
    ensures result.UCardinalityKeys() == (if key.Cardinality() <= UCardinalityKeys() then UCardinalityKeys() else key.Cardinality())
    ensures result.Model() == Model()[key.Model() := value]
    ensures result.Universe() == Universe()[key.Model() := value]
    ensures result.ULeafBits(context.keyWeight, context.valueWeight) <= MaxLeafWeight(ULeafBits(context.keyWeight, context.valueWeight),
        MaxLeafWeight(key.LeafBits(context.keyWeight), context.valueWeight(value)))
    ensures counter_out == counter_in + Cost(TraversalWork(), context,
      key.Size(context.keyWeight) + context.valueWeight(value))


  method Remove(key:Set<K>, ghost counter_in:nat, ghost context:MapContext<K,V>) returns (result:Map_Set_T<K, V>, ghost counter_out:nat)
    requires Valid()
    ensures result.Valid()
    ensures result.UCardinalityKeys() == UCardinalityKeys()
    ensures if key.Model() in Keys()
            then result.Cardinality() == Cardinality() - 1
            else result.Cardinality() == Cardinality()
    ensures result.Model() == Model() - {key.Model()}
    ensures result.Universe() == Universe()
    ensures result.Keys() == Keys() - {key.Model()}
    ensures result.SizeBound(context.keyWeight, context.valueWeight) <= SizeBound(context.keyWeight, context.valueWeight)
    ensures result.USizeBound(context.keyWeight, context.valueWeight) == USizeBound(context.keyWeight, context.valueWeight)
    ensures counter_out == counter_in + Cost(TraversalWork(), context,
      key.Size(context.keyWeight))


  method PickKey(ghost counter_in:nat, ghost context:MapContext<K,V>) returns (key:Set<K>, ghost counter_out:nat)
    requires Model() != map[]
    requires Valid()
    ensures key.Valid()
    ensures key.VolumeBound() <= UCardinalityKeys()
    ensures key.UVolumeBound() <= UCardinalityKeys()
    ensures key.Model() in Model().Keys
    ensures key.Universe() == key.Model()
    ensures key.USizeBound(context.keyWeight) == key.SizeBound(context.keyWeight)
    ensures key.SizeBound(context.keyWeight) <= SizeBound(context.keyWeight, context.valueWeight)
    ensures key.ULeafBits(context.keyWeight) <= LeafBits(context.keyWeight, context.valueWeight)
    ensures counter_out == counter_in + Cost(key.TraversalWork(), context)

  method Count(ghost counter_in:nat, ghost context:MapContext<K,V>) returns (cardinality:nat, ghost counter_out:nat)
    requires Valid()
    ensures cardinality == Cardinality()
    ensures counter_out == counter_in + Cost(1, context)

  method IsEmpty(ghost counter_in:nat, ghost context:MapContext<K,V>) returns (empty:bool, ghost counter_out:nat)
    requires Valid()
    ensures empty == (Model() == map[])
    ensures counter_out == counter_in + Cost(1, context)

  method Copy(ghost counter_in:nat, ghost context:MapContext<K,V>) returns (result:Map_Set_T<K, V>, ghost counter_out:nat)
    requires Valid()
    ensures result.Valid()
    ensures result.UCardinalityKeys() == CardinalityKeys()
    ensures result.UCardinalityKeys() <= UCardinalityKeys()
    ensures result.Model() == Model()
    ensures result.Universe() == Model()
    ensures result.SizeBound(context.keyWeight, context.valueWeight) == SizeBound(context.keyWeight, context.valueWeight) && result.USizeBound(context.keyWeight,
        context.valueWeight) == SizeBound(context.keyWeight, context.valueWeight)
    ensures counter_out == counter_in + Cost(TraversalWork(), context)

  // Bounding lemmas

  lemma u_leaf_bits_bound(bits:nat, keyWeight:K -> nat, valueWeight:V -> nat)
    requires 1 <= bits
    requires forall item | item in Universe() :: (child => MaxLeafBits_set(child, keyWeight))(item) <= bits && valueWeight(Universe()[item]) <= bits
    ensures ULeafBits(keyWeight, valueWeight) <= bits
  {
    max_leaf_bits_bound_map(Universe(), child => MaxLeafBits_set(child, keyWeight), valueWeight, bits);
  }

  lemma u_size_bound(volume:nat, bits:nat, keyWeight:K -> nat, valueWeight:V -> nat)
    requires UVolumeBound() <= volume && ULeafBits(keyWeight, valueWeight) <= bits && 1 <= bits
    ensures USizeBound(keyWeight, valueWeight) <= RepresentationSizeBound(volume, EntryWidth(bits))
  {
    representation_size_bound_monotonic(UVolumeBound(), EntryWidth(ULeafBits(keyWeight, valueWeight)), volume, EntryWidth(bits));
  }

  lemma {:isolate_assertions} within_bound(U:Map_Set_T<K, V>, context:MapContext<K,V>)
    requires Within(U)
    ensures Model().Keys <= U.Model().Keys
    ensures forall key | key in Model().Keys :: Model()[key] == U.Model()[key]
    ensures Universe().Keys <= U.Universe().Keys
    ensures forall key | key in Universe().Keys :: Universe()[key] == U.Universe()[key]
    ensures Cardinality() <= U.Cardinality() && UCardinality() <= U.UCardinality()
    ensures CardinalityKeys() <= U.CardinalityKeys() && UCardinalityKeys() <= U.UCardinalityKeys()
    ensures VolumeBound() <= U.VolumeBound() && UVolumeBound() <= U.UVolumeBound()
    ensures VolumeBoundKeys() <= U.VolumeBoundKeys() && UVolumeBoundKeys() <= U.UVolumeBoundKeys()
    ensures SizeBound(context.keyWeight, context.valueWeight) <= U.SizeBound(context.keyWeight, context.valueWeight)
    ensures USizeBound(context.keyWeight, context.valueWeight) <= U.USizeBound(context.keyWeight, context.valueWeight)
    ensures LeafBits(context.keyWeight, context.valueWeight) <= U.LeafBits(context.keyWeight, context.valueWeight)
    ensures ULeafBits(context.keyWeight, context.valueWeight) <= U.ULeafBits(context.keyWeight, context.valueWeight)
    ensures U.DefaultUniverse() ==> (UCardinality() <= U.Cardinality() && UCardinalityKeys() <= U.CardinalityKeys() &&
      UVolumeBound() <= U.VolumeBound() && UVolumeBoundKeys() <= U.VolumeBoundKeys() &&
      USizeBound(context.keyWeight, context.valueWeight) <= U.SizeBound(context.keyWeight, context.valueWeight) &&
      ULeafBits(context.keyWeight, context.valueWeight) <= U.LeafBits(context.keyWeight, context.valueWeight))
  {
    assert Cardinality() <= U.Cardinality() && CardinalityKeys() <= U.CardinalityKeys() by {
      subset_cardinality_bound_set(Model().Keys, U.Model().Keys);
      max_by_monotonic(Model().Keys, U.Model().Keys, item => |item|);
    }
    assert VolumeBound() <= U.VolumeBound() by {
      nonnegative_product_monotonic(Cardinality(), 1 + CardinalityKeys(), U.Cardinality(), 1 + U.CardinalityKeys());
    }
    assert UCardinality() <= U.UCardinality() && UCardinalityKeys() <= U.UCardinalityKeys() by {
      reveal UCardinalityKeys(), U.UCardinalityKeys();
      subset_cardinality_bound_set(Universe().Keys, U.Universe().Keys);
      max_by_monotonic(Universe().Keys, U.Universe().Keys, item => |item|);
    }
    assert UVolumeBound() <= U.UVolumeBound() by {
      nonnegative_product_monotonic(UCardinality(), 1 + UCardinalityKeys(), U.UCardinality(), 1 + U.UCardinalityKeys());
    }
    assert SizeBound(context.keyWeight, context.valueWeight) <= U.SizeBound(context.keyWeight, context.valueWeight) &&
      LeafBits(context.keyWeight, context.valueWeight) <= U.LeafBits(context.keyWeight, context.valueWeight) by {
      representation_submap_map_set_t(Model(), U.Model(), context.keyWeight, context.valueWeight);
    }
    assert USizeBound(context.keyWeight, context.valueWeight) <= U.USizeBound(context.keyWeight, context.valueWeight) &&
      ULeafBits(context.keyWeight, context.valueWeight) <= U.ULeafBits(context.keyWeight, context.valueWeight) by {
      representation_submap_map_set_t(Universe(), U.Universe(), context.keyWeight, context.valueWeight);
    }
    if U.DefaultUniverse() {
      assert U.UCardinalityKeys() == U.CardinalityKeys() by { reveal U.UCardinalityKeys(); }
      assert U.USizeBound(context.keyWeight, context.valueWeight) == U.SizeBound(context.keyWeight, context.valueWeight);
    }
  }

  lemma u_volume_bound(count:nat, key:nat)
    requires UCardinality() <= count && UCardinalityKeys() <= key
    ensures UVolumeBound() <= count*(1+key)
  {
    nonnegative_product_monotonic(UCardinality(), 1 + UCardinalityKeys(), count, 1 + key);
  }

  lemma u_cardinality_keys_bound(bound:nat)
    requires forall key | key in Universe().Keys :: |key| <= bound
    ensures UCardinalityKeys() <= bound
  {
    reveal UCardinalityKeys();
    max_by_bound(Universe().Keys, bound, item => |item|);
  }
}


// Maps whose keys are maps whose keys are sets
trait Map_MapSet_T<K(==), V(==), R(==)> extends MapFamily<map<set<K>, V>, R> {
  function ExecutableModel():map<map<set<K>, V>, R>
  ghost function {:opaque} Model():map<map<set<K>, V>, R> { ExecutableModel() }
  ghost function Universe():map<map<set<K>, V>, R>
  
  ghost predicate Valid()
    ensures Valid() ==> Model().Keys <= Universe().Keys
    ensures Valid() ==> (forall key | key in Model().Keys :: Model()[key] == Universe()[key])
  {
    Model().Keys <= Universe().Keys &&
    (forall key | key in Model().Keys :: Model()[key] == Universe()[key]) &&
    Cardinality() <= UCardinality() &&
    CardinalityKeys() <= UCardinalityKeys() &&
    CardinalityKeysKeys() <= UCardinalityKeysKeys() &&
    VolumeBound() <= UVolumeBound() &&
    VolumeBoundKeys() <= UVolumeBoundKeys() &&
    VolumeBoundKeysKeys() <= UVolumeBoundKeysKeys()
  }
  
  ghost function CardinalityKeys():nat { MaxCardinality_map(Model().Keys) }
  ghost function {:opaque} UCardinalityKeys():nat { MaxCardinality_map(Universe().Keys) }
  ghost function CardinalityKeysKeys():nat { MaxSetKeyCardinality_map_set_t(Model().Keys) }
  ghost function {:opaque} UCardinalityKeysKeys():nat { MaxSetKeyCardinality_map_set_t(Universe().Keys) }

  ghost function VolumeBound():(volume:nat)
    ensures Cardinality() <= volume
  { Cardinality() * (1 + VolumeBoundKeys()) }
  ghost function UVolumeBound():(volume:nat)
    ensures UCardinality() <= volume
  { UCardinality() * (1 + UVolumeBoundKeys()) }
  ghost function VolumeBoundKeys():nat { CardinalityKeys() * (1 + CardinalityKeysKeys()) }
  ghost function UVolumeBoundKeys():nat { UCardinalityKeys() * (1 + UCardinalityKeysKeys()) }
  ghost function VolumeBoundKeysKeys():nat { CardinalityKeysKeys() }
  ghost function UVolumeBoundKeysKeys():nat { UCardinalityKeysKeys() }

  ghost function Size(keyWeight:K -> nat, innerValueWeight:V -> nat, valueWeight:R -> nat):(size:nat)
    ensures 1+Cardinality() <= size
    ensures size <= SizeBound(keyWeight, innerValueWeight, valueWeight) <= 10*NatPower(size+1, 4)
  {
    representation_bound_map_mapset_t(Model(), keyWeight, innerValueWeight, valueWeight);
    size_properties_map(Model(), key => Size_map(key, child => Size_set(child, keyWeight), innerValueWeight), valueWeight);
    Size_map(Model(), key => Size_map(key, child => Size_set(child, keyWeight), innerValueWeight), valueWeight)
  }

  ghost function {:opaque} {:isolate_assertions} SizeBound(keyWeight:K -> nat, innerValueWeight:V -> nat, valueWeight:R -> nat):(size:nat)
    ensures size == RepresentationSizeBound(VolumeBound(), EntryWidth(LeafBits(keyWeight, innerValueWeight, valueWeight)))
    ensures size == RepresentationSizeBound_map_mapset_t(Model(), keyWeight, innerValueWeight, valueWeight)
    ensures 1 + 3*VolumeBound() <= size
    ensures VolumeBound() <= size && LeafBits(keyWeight, innerValueWeight, valueWeight) <= size
    ensures Cardinality() <= size && CardinalityKeys() <= size && CardinalityKeysKeys() <= size
    ensures VolumeBoundKeys() <= size && VolumeBoundKeysKeys() <= size
    ensures 1 <= size
    ensures Valid() ==> size <= USizeBound(keyWeight, innerValueWeight, valueWeight)
  {
    var size := RepresentationSizeBound(VolumeBound(), EntryWidth(LeafBits(keyWeight, innerValueWeight, valueWeight)));
    nonnegative_product_monotonic(VolumeBound(), 3, VolumeBound(), EntryWidth(LeafBits(keyWeight, innerValueWeight, valueWeight)));
    assert CardinalityKeysKeys() <= VolumeBoundKeys();
    assert VolumeBoundKeys() <= VolumeBound();
    assert Valid() ==> size <= USizeBound(keyWeight, innerValueWeight, valueWeight) by {
      if Valid() {
        representation_size_bound_monotonic(VolumeBound(), EntryWidth(LeafBits(keyWeight, innerValueWeight, valueWeight)),
          UVolumeBound(), EntryWidth(ULeafBits(keyWeight, innerValueWeight, valueWeight)));
      }
    }
    nat_multiplication_monotonic(3*VolumeBound(), 1, LeafBits(keyWeight, innerValueWeight, valueWeight));
    assert size == RepresentationSizeBound_map_mapset_t(Model(), keyWeight, innerValueWeight, valueWeight);
    size
  }

  ghost function {:opaque} USizeBound(keyWeight:K -> nat, innerValueWeight:V -> nat, valueWeight:R -> nat):(size:nat)
    ensures size == RepresentationSizeBound(UVolumeBound(), EntryWidth(ULeafBits(keyWeight, innerValueWeight, valueWeight)))
    ensures size == RepresentationSizeBound_map_mapset_t(Universe(), keyWeight, innerValueWeight, valueWeight)
    ensures 1 + 3*UVolumeBound() <= size
    ensures UVolumeBound() <= size && ULeafBits(keyWeight, innerValueWeight, valueWeight) <= size
    ensures UCardinality() <= size && UCardinalityKeys() <= size && UCardinalityKeysKeys() <= size
    ensures UVolumeBoundKeys() <= size && UVolumeBoundKeysKeys() <= size
    ensures 1 <= size
  {
    var size := RepresentationSizeBound(UVolumeBound(), EntryWidth(ULeafBits(keyWeight, innerValueWeight, valueWeight)));
    nonnegative_product_monotonic(UVolumeBound(), 3, UVolumeBound(), EntryWidth(ULeafBits(keyWeight, innerValueWeight, valueWeight)));
    reveal UCardinalityKeys(), UCardinalityKeysKeys();
    assert UCardinalityKeysKeys() <= UVolumeBoundKeys();
    assert UVolumeBoundKeys() <= UVolumeBound();
    assert size == RepresentationSizeBound_map_mapset_t(Universe(), keyWeight, innerValueWeight, valueWeight);
    size
  }

  ghost function LeafBits(keyWeight:K -> nat, innerValueWeight:V -> nat, valueWeight:R -> nat):(bits:nat)
    ensures 1 <= bits
    ensures Valid() ==> bits <= ULeafBits(keyWeight, innerValueWeight, valueWeight)
  {
    representation_submap_map_mapset_t(Model(), Universe(), keyWeight, innerValueWeight, valueWeight, Valid());
    MaxLeafBits_map_mapset_t(Model(), keyWeight, innerValueWeight, valueWeight)
  }
  ghost function ULeafBits(keyWeight:K -> nat, innerValueWeight:V -> nat, valueWeight:R -> nat):(bits:nat)
    ensures 1 <= bits
  { MaxLeafBits_map_mapset_t(Universe(), keyWeight, innerValueWeight, valueWeight) }

  ghost function Cost(work:nat, context:NestedMapContext<K,V,R>, operandSize:nat := 0):(cost:nat)
    ensures
      (work <= context.bound+1 && SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) <= context.bound && operandSize <= context.bound)
      ==> (cost <= BudgetOperation(context.bound))
  {
    var size := Size(context.keyWeight, context.innerValueWeight, context.valueWeight);
    collection_step_bound(work, size, operandSize, context.bound);
    CostRepresentation(work, size, operandSize)
  }

  method Equal(other:Map_MapSet_T<K, V, R>, ghost counter_in:nat, ghost context:NestedMapContext<K,V,R>)
      returns (equal:bool, ghost counter_out:nat)
    requires Valid() && other.Valid()
    ensures equal == (Model() == other.Model())
    ensures counter_out == counter_in + Cost(CombinedTraversalWork(other), context,
      other.Size(context.keyWeight, context.innerValueWeight, context.valueWeight))

  method Get(key:Map_Set_T<K, V>, ghost counter_in:nat, ghost context:NestedMapContext<K,V,R>) returns (value:R, ghost counter_out:nat)
    requires Valid()
    requires key.Model() in Model().Keys
    ensures value == Model()[key.Model()]
    ensures context.valueWeight(value) <= SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight)
    ensures counter_out == counter_in + Cost(TraversalWork(), context,
      key.Size(context.keyWeight, context.innerValueWeight))


  method ContainsKey(key:Map_Set_T<K, V>, ghost counter_in:nat, ghost context:NestedMapContext<K,V,R>) returns (contains:bool, ghost counter_out:nat)
    requires Valid()
    ensures contains == (key.Model() in Model().Keys)
    ensures counter_out == counter_in + Cost(TraversalWork(), context,
      key.Size(context.keyWeight, context.innerValueWeight))

  method Insert(key:Map_Set_T<K, V>, value:R, ghost counter_in:nat, ghost context:NestedMapContext<K,V,R>)
      returns (result:Map_MapSet_T<K, V, R>, ghost counter_out:nat)
    requires Valid()
    ensures result.Valid()
    ensures result.Cardinality() <= Cardinality() + 1
    ensures result.UCardinalityKeys() == (if key.Cardinality() <= UCardinalityKeys() then UCardinalityKeys() else key.Cardinality())
    ensures result.UCardinalityKeysKeys() == (if key.CardinalityKeys() <= UCardinalityKeysKeys() then UCardinalityKeysKeys() else key.CardinalityKeys())
    ensures result.Model() == Model()[key.Model() := value]
    ensures result.Universe() == Universe()[key.Model() := value]
    ensures result.ULeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight) <=
          MaxLeafWeight(ULeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight),
            MaxLeafWeight(key.LeafBits(context.keyWeight, context.innerValueWeight), context.valueWeight(value)))
    ensures counter_out == counter_in + Cost(TraversalWork(), context,
      key.Size(context.keyWeight, context.innerValueWeight) + context.valueWeight(value))


  method Remove(key:Map_Set_T<K, V>, ghost counter_in:nat, ghost context:NestedMapContext<K,V,R>)
      returns (result:Map_MapSet_T<K, V, R>, ghost counter_out:nat)
    requires Valid()
    ensures result.Valid()
    ensures result.UCardinalityKeys() == UCardinalityKeys()
    ensures result.UCardinalityKeysKeys() == UCardinalityKeysKeys()
    ensures if key.Model() in Keys()
            then result.Cardinality() == Cardinality() - 1
            else result.Cardinality() == Cardinality()
    ensures result.Model() == Model() - {key.Model()}
    ensures result.Universe() == Universe()
    ensures result.Keys() == Keys() - {key.Model()}
    ensures result.SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) <= SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight)
    ensures result.USizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) == USizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight)
    ensures counter_out == counter_in + Cost(TraversalWork(), context,
      key.Size(context.keyWeight, context.innerValueWeight))


  method PickKey(ghost counter_in:nat, ghost context:NestedMapContext<K,V,R>) returns (key:Map_Set_T<K, V>, ghost counter_out:nat)
    requires Model() != map[]
    requires Valid()
    ensures key.Valid()
    ensures key.Cardinality() <= UCardinalityKeys()
    ensures key.UCardinality() <= UCardinalityKeys()
    ensures key.CardinalityKeys() <= UCardinalityKeysKeys()
    ensures key.UCardinalityKeys() <= UCardinalityKeysKeys()
    ensures key.VolumeBound() <= UVolumeBoundKeys()
    ensures key.UVolumeBound() <= UVolumeBoundKeys()
    ensures key.Model() in Model().Keys
    ensures key.Universe() == key.Model()
    ensures key.USizeBound(context.keyWeight, context.innerValueWeight) == key.SizeBound(context.keyWeight, context.innerValueWeight)
    ensures key.SizeBound(context.keyWeight, context.innerValueWeight) <= SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight)
    ensures key.ULeafBits(context.keyWeight, context.innerValueWeight) <= LeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight)
    ensures counter_out == counter_in + Cost(key.TraversalWork(), context)

  method Count(ghost counter_in:nat, ghost context:NestedMapContext<K,V,R>) returns (cardinality:nat, ghost counter_out:nat)
    requires Valid()
    ensures cardinality == Cardinality()
    ensures counter_out == counter_in + Cost(1, context)

  method IsEmpty(ghost counter_in:nat, ghost context:NestedMapContext<K,V,R>) returns (empty:bool, ghost counter_out:nat)
    requires Valid()
    ensures empty == (Model() == map[])
    ensures counter_out == counter_in + Cost(1, context)

  method Copy(ghost counter_in:nat, ghost context:NestedMapContext<K,V,R>) returns (result:Map_MapSet_T<K, V, R>, ghost counter_out:nat)
    requires Valid()
    ensures result.Valid()
    ensures result.UCardinalityKeys() == CardinalityKeys()
    ensures result.UCardinalityKeysKeys() == CardinalityKeysKeys()
    ensures result.UCardinalityKeys() <= UCardinalityKeys()
    ensures result.UCardinalityKeysKeys() <= UCardinalityKeysKeys()
    ensures result.Model() == Model()
    ensures result.Universe() == Model()
    ensures result.SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) == SizeBound(context.keyWeight, context.innerValueWeight,
        context.valueWeight) && result.USizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) == SizeBound(context.keyWeight,
        context.innerValueWeight, context.valueWeight)
    ensures counter_out == counter_in + Cost(TraversalWork(), context)

  // Bounding lemmas

  lemma u_leaf_bits_bound(bits:nat, keyWeight:K -> nat, innerValueWeight:V -> nat, valueWeight:R -> nat)
    requires 1 <= bits
    requires forall item | item in Universe() :: (child => MaxLeafBits_map_set_t(child, keyWeight, innerValueWeight))(item) <= bits && valueWeight(Universe()[item]) <= bits
    ensures ULeafBits(keyWeight, innerValueWeight, valueWeight) <= bits
  {
    max_leaf_bits_bound_map(Universe(), child => MaxLeafBits_map_set_t(child, keyWeight, innerValueWeight), valueWeight, bits);
  }

  lemma u_size_bound(volume:nat, bits:nat, keyWeight:K -> nat, innerValueWeight:V -> nat, valueWeight:R -> nat)
    requires UVolumeBound() <= volume && ULeafBits(keyWeight, innerValueWeight, valueWeight) <= bits && 1 <= bits
    ensures USizeBound(keyWeight, innerValueWeight, valueWeight) <= RepresentationSizeBound(volume, EntryWidth(bits))
  {
    representation_size_bound_monotonic(UVolumeBound(), EntryWidth(ULeafBits(keyWeight, innerValueWeight, valueWeight)), volume, EntryWidth(bits));
  }

  lemma {:isolate_assertions} within_bound(U:Map_MapSet_T<K, V, R>, context:NestedMapContext<K,V,R>)
    requires Within(U)
    ensures Model().Keys <= U.Model().Keys
    ensures forall key | key in Model().Keys :: Model()[key] == U.Model()[key]
    ensures Universe().Keys <= U.Universe().Keys
    ensures forall key | key in Universe().Keys :: Universe()[key] == U.Universe()[key]
    ensures Cardinality() <= U.Cardinality() && UCardinality() <= U.UCardinality()
    ensures CardinalityKeys() <= U.CardinalityKeys() && UCardinalityKeys() <= U.UCardinalityKeys()
    ensures CardinalityKeysKeys() <= U.CardinalityKeysKeys() && UCardinalityKeysKeys() <= U.UCardinalityKeysKeys()
    ensures VolumeBound() <= U.VolumeBound() && UVolumeBound() <= U.UVolumeBound()
    ensures VolumeBoundKeys() <= U.VolumeBoundKeys() && UVolumeBoundKeys() <= U.UVolumeBoundKeys()
    ensures VolumeBoundKeysKeys() <= U.VolumeBoundKeysKeys() && UVolumeBoundKeysKeys() <= U.UVolumeBoundKeysKeys()
    ensures SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) <=
      U.SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight)
    ensures USizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) <=
      U.USizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight)
    ensures LeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight) <=
      U.LeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight)
    ensures ULeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight) <=
      U.ULeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight)
    ensures U.DefaultUniverse() ==> (UCardinality() <= U.Cardinality() && UCardinalityKeys() <= U.CardinalityKeys() &&
      UCardinalityKeysKeys() <= U.CardinalityKeysKeys() &&
      UVolumeBound() <= U.VolumeBound() && UVolumeBoundKeys() <= U.VolumeBoundKeys() &&
      UVolumeBoundKeysKeys() <= U.VolumeBoundKeysKeys() &&
      USizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) <=
        U.SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) &&
      ULeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight) <=
        U.LeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight))
  {
    assert Cardinality() <= U.Cardinality() && CardinalityKeys() <= U.CardinalityKeys() &&
      CardinalityKeysKeys() <= U.CardinalityKeysKeys() by {
      subset_cardinality_bound_set(Model().Keys, U.Model().Keys);
      max_by_monotonic(Model().Keys, U.Model().Keys, item => |item|);
      max_by_monotonic(Model().Keys, U.Model().Keys, KeyCardinality_map_set_t);
    }
    assert VolumeBoundKeys() <= U.VolumeBoundKeys() by {
      nonnegative_product_monotonic(CardinalityKeys(), 1 + CardinalityKeysKeys(), U.CardinalityKeys(), 1 + U.CardinalityKeysKeys());
    }
    assert VolumeBound() <= U.VolumeBound() by {
      nonnegative_product_monotonic(Cardinality(), 1 + VolumeBoundKeys(), U.Cardinality(), 1 + U.VolumeBoundKeys());
    }
    assert UCardinality() <= U.UCardinality() && UCardinalityKeys() <= U.UCardinalityKeys() &&
      UCardinalityKeysKeys() <= U.UCardinalityKeysKeys() by {
      reveal UCardinalityKeys(), UCardinalityKeysKeys(), U.UCardinalityKeys(), U.UCardinalityKeysKeys();
      subset_cardinality_bound_set(Universe().Keys, U.Universe().Keys);
      max_by_monotonic(Universe().Keys, U.Universe().Keys, item => |item|);
      max_by_monotonic(Universe().Keys, U.Universe().Keys, KeyCardinality_map_set_t);
    }
    assert UVolumeBoundKeys() <= U.UVolumeBoundKeys() by {
      nonnegative_product_monotonic(UCardinalityKeys(), 1 + UCardinalityKeysKeys(), U.UCardinalityKeys(), 1 + U.UCardinalityKeysKeys());
    }
    assert UVolumeBound() <= U.UVolumeBound() by {
      nonnegative_product_monotonic(UCardinality(), 1 + UVolumeBoundKeys(), U.UCardinality(), 1 + U.UVolumeBoundKeys());
    }
    assert SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) <=
        U.SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) &&
      LeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight) <=
        U.LeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight) by {
      representation_submap_map_mapset_t(Model(), U.Model(), context.keyWeight, context.innerValueWeight, context.valueWeight);
    }
    assert USizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) <=
        U.USizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) &&
      ULeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight) <=
        U.ULeafBits(context.keyWeight, context.innerValueWeight, context.valueWeight) by {
      representation_submap_map_mapset_t(Universe(), U.Universe(), context.keyWeight, context.innerValueWeight, context.valueWeight);
    }
    if U.DefaultUniverse() {
      assert U.UCardinalityKeys() == U.CardinalityKeys() && U.UCardinalityKeysKeys() == U.CardinalityKeysKeys() by {
        reveal U.UCardinalityKeys(), U.UCardinalityKeysKeys();
      }
      assert U.UVolumeBoundKeys() == U.VolumeBoundKeys();
      assert U.UVolumeBound() == U.VolumeBound();
      assert U.USizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight) ==
        U.SizeBound(context.keyWeight, context.innerValueWeight, context.valueWeight);
    }
  }

  lemma u_volume_bound(count:nat, keys:nat, elements:nat)
    requires UCardinality() <= count && UCardinalityKeys() <= keys
    requires UCardinalityKeysKeys() <= elements
    ensures UVolumeBound() <= count*(1+keys*(1+elements))
    ensures UVolumeBoundKeys() <= keys*(1+elements)
    ensures UVolumeBoundKeysKeys() <= elements
  {
    nonnegative_product_monotonic(UCardinalityKeys(), 1 + UCardinalityKeysKeys(), keys, 1 + elements);
    nonnegative_product_monotonic(UCardinality(), 1 + UVolumeBoundKeys(), count, 1 + keys*(1+elements));
  }

  lemma u_cardinality_keys_bound(bound:nat)
    requires forall key | key in Universe().Keys :: |key| <= bound
    ensures UCardinalityKeys() <= bound
  {
    reveal UCardinalityKeys();
    max_by_bound(Universe().Keys, bound, item => |item|);
  }

  lemma u_cardinality_keys_keys_bound(bound:nat)
    requires forall key | key in Universe().Keys ::
      forall question | question in key.Keys :: |question| <= bound
    ensures UCardinalityKeysKeys() <= bound
  {
    reveal UCardinalityKeysKeys();
    max_set_key_cardinality_bound_map_set_t(Universe().Keys, bound);
  }
}


// Construction cost for all map shapes, independent of key and value types
ghost function CostNewMap():nat
{ CostRepresentation(1, 1) }
