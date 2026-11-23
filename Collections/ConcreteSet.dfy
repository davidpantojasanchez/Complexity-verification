include "Set.dfy"


class ConcreteSet<T(==)> extends Set<T> {
  const elements:set<T>
  ghost const universe:set<T>

  constructor(elements_in:set<T>, ghost universe_in:set<T> := elements_in)
    requires elements_in <= universe_in
    ensures Valid()
    ensures Model() == elements_in
    ensures Universe() == universe_in
  {
    elements := elements_in;
    universe := universe_in;
    reveal Model();
    subset_cardinality_bound_set(elements_in, universe_in);
  }

  function ExecutableModel():set<T> { elements }
  ghost function Universe():set<T> { universe }

  method Pick(ghost counter_in:nat, ghost context:SetContext<T>) returns (e:T, ghost counter_out:nat)
    requires Model() != {}
    requires Valid()
    ensures e in Model()
    ensures e in Universe()
    ensures counter_out == counter_in + Cost(1, context)
    ensures context.weight(e) <= SizeBound(context.weight)
    ensures context.weight(e) <= LeafBits(context.weight)
  {
    reveal Model();
    e :| e in elements;
    max_leaf_bits_member_set(Model(), context.weight, e);
    counter_out := counter_in + Cost(1, context);
  }

  method IsEmpty(ghost counter_in:nat, ghost context:SetContext<T>) returns (b:bool, ghost counter_out:nat)
    requires Valid()
    ensures b == (Model() == {})
    ensures counter_out == counter_in + Cost(1, context)
  {
    reveal Model();
    b := elements == {};
    counter_out := counter_in + Cost(1, context);
  }

  method Count(ghost counter_in:nat, ghost context:SetContext<T>) returns (cardinality:nat, ghost counter_out:nat)
    requires Valid()
    ensures cardinality == Cardinality()
    ensures counter_out == counter_in + Cost(1, context)
  {
    reveal Model();
    cardinality := |elements|;
    counter_out := counter_in + Cost(1, context);
  }

  method Equal(other:Set<T>, ghost counter_in:nat, ghost context:SetContext<T>) returns (equal:bool, ghost counter_out:nat)
    requires Valid() && other.Valid()
    ensures equal == (Model() == other.Model())
    ensures counter_out == counter_in + Cost(CombinedTraversalWork(other), context, other.Size(context.weight))
  {
    reveal Model(), other.Model();
    equal := elements == other.ExecutableModel();
    counter_out := counter_in + Cost(CombinedTraversalWork(other), context, other.Size(context.weight));
  }

  method Contains(e:T, ghost counter_in:nat, ghost context:SetContext<T>) returns (b:bool, ghost counter_out:nat)
    requires Valid()
    ensures b == (e in Model())
    ensures counter_out == counter_in + Cost(TraversalWork(), context, context.weight(e))
  {
    reveal Model();
    b := e in elements;
    counter_out := counter_in + Cost(TraversalWork(), context, context.weight(e));
  }

  method Add(e:T, ghost counter_in:nat, ghost context:SetContext<T>) returns (R:Set<T>, ghost counter_out:nat)
    requires Valid()
    ensures R.Valid()
    ensures if e in Model() then R.Cardinality() == Cardinality()
            else R.Cardinality() == Cardinality() + 1
    ensures R.Universe() == Universe() + {e}
    ensures R.Model() == Model() + {e}
    ensures counter_out == counter_in + Cost(TraversalWork(), context, context.weight(e))
    ensures R.ULeafBits(context.weight) <= MaxLeafWeight(ULeafBits(context.weight), context.weight(e))
  {
    reveal Model();
    R := new ConcreteSet(elements + {e}, universe + {e});
    if e in elements {
      assert elements + {e} == elements;
    } else {
      assert |elements + {e}| == |elements| + 1;
    }
    max_leaf_bits_insert_set(Universe(), context.weight, e);
    counter_out := counter_in + Cost(TraversalWork(), context, context.weight(e));
  }

  method Remove(e:T, ghost counter_in:nat, ghost context:SetContext<T>) returns (R:Set<T>, ghost counter_out:nat)
    requires Valid()
    ensures R.Valid()
    ensures if e !in Model() then R.Cardinality() == Cardinality()
            else R.Cardinality() == Cardinality() - 1
    ensures R.Universe() == Universe()
    ensures R.Model() == Model() - {e}
    ensures counter_out == counter_in + Cost(TraversalWork(), context, context.weight(e))
    ensures R.SizeBound(context.weight) <= SizeBound(context.weight)
    ensures R.USizeBound(context.weight) == USizeBound(context.weight)
  {
    reveal Model();
    R := new ConcreteSet(elements - {e}, universe);
    representation_subset_set(R.Model(), Model(), context.weight);
    counter_out := counter_in + Cost(TraversalWork(), context, context.weight(e));
  }

  method Copy(ghost counter_in:nat, ghost context:SetContext<T>) returns (R:Set<T>, ghost counter_out:nat)
    requires Valid()
    ensures R.Valid()
    ensures R.Model() == Model()
    ensures R.Universe() == Model()
    ensures counter_out == counter_in + Cost(TraversalWork(), context)
    ensures R.SizeBound(context.weight) == SizeBound(context.weight) && R.USizeBound(context.weight) == SizeBound(context.weight)
  {
    reveal Model();
    R := new ConcreteSet(elements);
    counter_out := counter_in + Cost(TraversalWork(), context);
  }
}


class ConcreteSetSet<T(==)> extends SetSet<T> {
  const elements:set<set<T>>
  ghost const universe:set<set<T>>

  constructor(elements_in:set<set<T>>, ghost universe_in:set<set<T>> := elements_in)
    requires elements_in <= universe_in
    ensures Valid()
    ensures Model() == elements_in
    ensures Universe() == universe_in
  {
    elements := elements_in;
    universe := universe_in;
    reveal Model();
    subset_cardinality_bound_set(elements_in, universe_in);
    reveal UCardinality1();
    max_by_monotonic(elements_in, universe_in, item => |item|);
    nonnegative_product_monotonic(|elements_in|, 1 + MaxCardinality_set(elements_in), |universe_in|, 1 + MaxCardinality_set(universe_in));
  }

  function ExecutableModel():set<set<T>> { elements }
  ghost function Universe():set<set<T>> { universe }

  method Pick(ghost counter_in:nat, ghost context:SetContext<T>) returns (e:Set<T>, ghost counter_out:nat)
    requires Model() != {}
    requires Valid()
    ensures e.Valid()
    ensures e.VolumeBound() <= UCardinality1()
    ensures e.UVolumeBound() <= UCardinality1()
    ensures e.Model() in Model()
    ensures e.Universe() == e.Model()
    ensures counter_out == counter_in + Cost(e.TraversalWork(), context)
    ensures e.USizeBound(context.weight) == e.SizeBound(context.weight)
    ensures e.SizeBound(context.weight) <= SizeBound(context.weight)
    ensures e.ULeafBits(context.weight) <= LeafBits(context.weight)
  {
    reveal Model();
    var chosen:set<T> :| chosen in elements;
    reveal UCardinality1();
    max_by_member(universe, chosen, item => |item|);
    e := new ConcreteSet(chosen);
    representation_member_setset(Model(), context.weight, e.Model());
    counter_out := counter_in + Cost(e.TraversalWork(), context);
  }

  method IsEmpty(ghost counter_in:nat, ghost context:SetContext<T>) returns (b:bool, ghost counter_out:nat)
    requires Valid()
    ensures b == (Model() == {})
    ensures counter_out == counter_in + Cost(1, context)
  {
    reveal Model();
    b := elements == {};
    counter_out := counter_in + Cost(1, context);
  }

  method Count(ghost counter_in:nat, ghost context:SetContext<T>) returns (cardinality:nat, ghost counter_out:nat)
    requires Valid()
    ensures cardinality == Cardinality()
    ensures counter_out == counter_in + Cost(1, context)
  {
    reveal Model();
    cardinality := |elements|;
    counter_out := counter_in + Cost(1, context);
  }

  method Equal(other:SetSet<T>, ghost counter_in:nat, ghost context:SetContext<T>) returns (equal:bool, ghost counter_out:nat)
    requires Valid() && other.Valid()
    ensures equal == (Model() == other.Model())
    ensures counter_out == counter_in + Cost(CombinedTraversalWork(other), context, other.Size(context.weight))
  {
    reveal Model(), other.Model();
    equal := elements == other.ExecutableModel();
    counter_out := counter_in + Cost(CombinedTraversalWork(other), context, other.Size(context.weight));
  }

  method Contains(e:Set<T>, ghost counter_in:nat, ghost context:SetContext<T>) returns (b:bool, ghost counter_out:nat)
    requires Valid()
    ensures b == (e.Model() in Model())
    ensures counter_out == counter_in + Cost(TraversalWork(), context, e.Size(context.weight))
  {
    reveal Model();
    reveal e.Model();
    b := e.ExecutableModel() in elements;
    counter_out := counter_in + Cost(TraversalWork(), context, e.Size(context.weight));
  }

  method Add(e:Set<T>, ghost counter_in:nat, ghost context:SetContext<T>) returns (R:SetSet<T>, ghost counter_out:nat)
    requires Valid()
    ensures R.Valid()
    ensures if e.Model() in Model() then R.Cardinality() == Cardinality()
            else R.Cardinality() == Cardinality() + 1
    ensures R.UCardinality1() == (if e.Cardinality() <= UCardinality1() then UCardinality1() else e.Cardinality())
    ensures R.Universe() == Universe() + {e.Model()}
    ensures R.Model() == Model() + {e.Model()}
    ensures counter_out == counter_in + Cost(TraversalWork(), context, e.Size(context.weight))
    ensures R.ULeafBits(context.weight) <= MaxLeafWeight(ULeafBits(context.weight), e.LeafBits(context.weight))
  {
    reveal Model();
    reveal e.Model();
    R := new ConcreteSetSet(elements + {e.ExecutableModel()}, universe + {e.ExecutableModel()});
    add_universe_measures_set_set(this, R, e);
    if e.ExecutableModel() in elements {
      assert elements + {e.ExecutableModel()} == elements;
    } else {
      assert |elements + {e.ExecutableModel()}| == |elements| + 1;
    }
    max_leaf_bits_insert_set(Universe(), child => MaxLeafBits_set(child, context.weight), e.Model());
    counter_out := counter_in + Cost(TraversalWork(), context, e.Size(context.weight));
  }

  method Remove(e:Set<T>, ghost counter_in:nat, ghost context:SetContext<T>) returns (R:SetSet<T>, ghost counter_out:nat)
    requires Valid()
    ensures R.Valid()
    ensures R.UCardinality1() == UCardinality1()
    ensures if e.Model() !in Model() then R.Cardinality() == Cardinality()
            else R.Cardinality() == Cardinality() - 1
    ensures R.Universe() == Universe()
    ensures R.Model() == Model() - {e.Model()}
    ensures counter_out == counter_in + Cost(TraversalWork(), context, e.Size(context.weight))
    ensures R.SizeBound(context.weight) <= SizeBound(context.weight)
    ensures R.USizeBound(context.weight) == USizeBound(context.weight)
  {
    reveal Model();
    reveal e.Model();
    R := new ConcreteSetSet(elements - {e.ExecutableModel()}, universe);
    reveal UCardinality1(), R.UCardinality1();
    representation_subset_setset(R.Model(), Model(), context.weight);
    counter_out := counter_in + Cost(TraversalWork(), context, e.Size(context.weight));
  }

  method Copy(ghost counter_in:nat, ghost context:SetContext<T>) returns (R:SetSet<T>, ghost counter_out:nat)
    requires Valid()
    ensures R.Valid()
    ensures R.UCardinality1() == Cardinality1()
    ensures R.UCardinality1() <= UCardinality1()
    ensures R.Model() == Model()
    ensures R.Universe() == Model()
    ensures counter_out == counter_in + Cost(TraversalWork(), context)
    ensures R.SizeBound(context.weight) == SizeBound(context.weight) && R.USizeBound(context.weight) == SizeBound(context.weight)
  {
    reveal Model();
    R := new ConcreteSetSet(elements);
    reveal R.UCardinality1();
    counter_out := counter_in + Cost(TraversalWork(), context);
  }
}


class ConcreteSetSetSet<T(==)> extends SetSetSet<T> {
  const elements:set<set<set<T>>>
  ghost const universe:set<set<set<T>>>

  constructor(elements_in:set<set<set<T>>>, ghost universe_in:set<set<set<T>>> := elements_in)
    requires elements_in <= universe_in
    ensures Valid()
    ensures Model() == elements_in
    ensures Universe() == universe_in
  {
    elements := elements_in;
    universe := universe_in;
    reveal Model();
    subset_cardinality_bound_set(elements_in, universe_in);
    reveal UCardinality1(), UCardinality2();
    max_by_monotonic(elements_in, universe_in, item => |item|);
    max_by_monotonic(elements_in, universe_in, item => MaxCardinality_set(item));
    nonnegative_product_monotonic(MaxCardinality_set(elements_in), 1 + MaxMemberCardinality_setset(elements_in), MaxCardinality_set(universe_in),
        1 + MaxMemberCardinality_setset(universe_in));
    nonnegative_product_monotonic(|elements_in|, 1 + MaxCardinality_set(elements_in) * (1 + MaxMemberCardinality_setset(elements_in)), |universe_in|,
        1 + MaxCardinality_set(universe_in) * (1 + MaxMemberCardinality_setset(universe_in)));
  }

  function ExecutableModel():set<set<set<T>>> { elements }
  ghost function Universe():set<set<set<T>>> { universe }

  method Pick(ghost counter_in:nat, ghost context:SetContext<T>) returns (e:SetSet<T>, ghost counter_out:nat)
    requires Model() != {}
    requires Valid()
    ensures e.Valid()
    ensures e.Cardinality() <= UCardinality1() && e.UCardinality() <= UCardinality1()
    ensures e.Cardinality1() <= UCardinality2() && e.UCardinality1() <= UCardinality2()
    ensures e.VolumeBound() <= UVolumeBound1()
    ensures e.UVolumeBound() <= UVolumeBound1()
    ensures e.UVolumeBound1() <= UVolumeBound2()
    ensures e.Model() in Model()
    ensures e.Universe() == e.Model()
    ensures counter_out == counter_in + Cost(e.TraversalWork(), context)
    ensures e.USizeBound(context.weight) == e.SizeBound(context.weight)
    ensures e.SizeBound(context.weight) <= SizeBound(context.weight)
    ensures e.ULeafBits(context.weight) <= LeafBits(context.weight)
  {
    reveal Model();
    var chosen:set<set<T>> :| chosen in elements;
    reveal UCardinality1(), UCardinality2();
    max_by_member(universe, chosen, item => |item|);
    max_by_member(universe, chosen, item => MaxCardinality_set(item));
    nonnegative_product_monotonic(|chosen|, 1 + MaxCardinality_set(chosen), UCardinality1(), 1 + UCardinality2());
    e := new ConcreteSetSet(chosen);
    reveal e.UCardinality1();
    representation_member_setsetset(Model(), context.weight, e.Model());
    counter_out := counter_in + Cost(e.TraversalWork(), context);
  }

  method IsEmpty(ghost counter_in:nat, ghost context:SetContext<T>) returns (b:bool, ghost counter_out:nat)
    requires Valid()
    ensures b == (Model() == {})
    ensures counter_out == counter_in + Cost(1, context)
  {
    reveal Model();
    b := elements == {};
    counter_out := counter_in + Cost(1, context);
  }

  method Count(ghost counter_in:nat, ghost context:SetContext<T>) returns (cardinality:nat, ghost counter_out:nat)
    requires Valid()
    ensures cardinality == Cardinality()
    ensures counter_out == counter_in + Cost(1, context)
  {
    reveal Model();
    cardinality := |elements|;
    counter_out := counter_in + Cost(1, context);
  }

  method Equal(other:SetSetSet<T>, ghost counter_in:nat, ghost context:SetContext<T>) returns (equal:bool, ghost counter_out:nat)
    requires Valid() && other.Valid()
    ensures equal == (Model() == other.Model())
    ensures counter_out == counter_in + Cost(CombinedTraversalWork(other), context, other.Size(context.weight))
  {
    reveal Model(), other.Model();
    equal := elements == other.ExecutableModel();
    counter_out := counter_in + Cost(CombinedTraversalWork(other), context, other.Size(context.weight));
  }

  method Contains(e:SetSet<T>, ghost counter_in:nat, ghost context:SetContext<T>) returns (b:bool, ghost counter_out:nat)
    requires Valid()
    ensures b == (e.Model() in Model())
    ensures counter_out == counter_in + Cost(TraversalWork(), context, e.Size(context.weight))
  {
    reveal Model();
    reveal e.Model();
    b := e.ExecutableModel() in elements;
    counter_out := counter_in + Cost(TraversalWork(), context, e.Size(context.weight));
  }

  method Add(e:SetSet<T>, ghost counter_in:nat, ghost context:SetContext<T>) returns (R:SetSetSet<T>, ghost counter_out:nat)
    requires Valid()
    ensures R.Valid()
    ensures if e.Model() in Model() then R.Cardinality() == Cardinality()
            else R.Cardinality() == Cardinality() + 1
    ensures R.UCardinality1() == (if e.Cardinality() <= UCardinality1() then UCardinality1() else e.Cardinality())
    ensures R.UCardinality2() == (if e.Cardinality1() <= UCardinality2() then UCardinality2() else e.Cardinality1())
    ensures R.Universe() == Universe() + {e.Model()}
    ensures R.Model() == Model() + {e.Model()}
    ensures counter_out == counter_in + Cost(TraversalWork(), context, e.Size(context.weight))
    ensures R.ULeafBits(context.weight) <= MaxLeafWeight(ULeafBits(context.weight), e.LeafBits(context.weight))
  {
    reveal Model();
    reveal e.Model();
    R := new ConcreteSetSetSet(elements + {e.ExecutableModel()}, universe + {e.ExecutableModel()});
    add_universe_measures_set_set_set(this, R, e);
    if e.ExecutableModel() in elements {
      assert elements + {e.ExecutableModel()} == elements;
    } else {
      assert |elements + {e.ExecutableModel()}| == |elements| + 1;
    }
    max_leaf_bits_insert_set(Universe(), child => MaxLeafBits_setset(child, context.weight), e.Model());
    counter_out := counter_in + Cost(TraversalWork(), context, e.Size(context.weight));
  }

  method Remove(e:SetSet<T>, ghost counter_in:nat, ghost context:SetContext<T>) returns (R:SetSetSet<T>, ghost counter_out:nat)
    requires Valid()
    ensures R.Valid()
    ensures R.UCardinality1() == UCardinality1()
    ensures R.UCardinality2() == UCardinality2()
    ensures R.UVolumeBound1() <= UVolumeBound1()
    ensures R.UVolumeBound2() <= UVolumeBound2()
    ensures if e.Model() !in Model() then R.Cardinality() == Cardinality()
            else R.Cardinality() == Cardinality() - 1
    ensures R.Universe() == Universe()
    ensures R.Model() == Model() - {e.Model()}
    ensures counter_out == counter_in + Cost(TraversalWork(), context, e.Size(context.weight))
    ensures R.SizeBound(context.weight) <= SizeBound(context.weight)
    ensures R.USizeBound(context.weight) == USizeBound(context.weight)
  {
    reveal Model();
    reveal e.Model();
    R := new ConcreteSetSetSet(elements - {e.ExecutableModel()}, universe);
    reveal UCardinality1(), UCardinality2(), R.UCardinality1(), R.UCardinality2();
    representation_subset_setsetset(R.Model(), Model(), context.weight);
    counter_out := counter_in + Cost(TraversalWork(), context, e.Size(context.weight));
  }

  method Copy(ghost counter_in:nat, ghost context:SetContext<T>) returns (R:SetSetSet<T>, ghost counter_out:nat)
    requires Valid()
    ensures R.Valid()
    ensures R.UCardinality1() == Cardinality1()
    ensures R.UCardinality2() == Cardinality2()
    ensures R.UVolumeBound1() == VolumeBound1()
    ensures R.UVolumeBound2() == VolumeBound2()
    ensures R.UVolumeBound1() <= UVolumeBound1()
    ensures R.UVolumeBound2() <= UVolumeBound2()
    ensures R.Model() == Model()
    ensures R.Universe() == Model()
    ensures counter_out == counter_in + Cost(TraversalWork(), context)
    ensures R.SizeBound(context.weight) == SizeBound(context.weight) && R.USizeBound(context.weight) == SizeBound(context.weight)
  {
    reveal Model();
    R := new ConcreteSetSetSet(elements);
    reveal R.UCardinality1(), R.UCardinality2();
    counter_out := counter_in + Cost(TraversalWork(), context);
  }
}


method New_Set<T(==)>(ghost counter_in:nat := 0, ghost universe:set<T> := {})
    returns (R:Set<T>, ghost counter_out:nat)
  ensures R.Valid()
  ensures R.Model() == {}
  ensures R.Universe() == universe
  ensures counter_out == counter_in + CostNew_SetFamily()
{
  R := new ConcreteSet({}, universe);
  counter_out := counter_in + CostNew_SetFamily();
}

method New_SetSet<T(==)>(ghost counter_in:nat := 0, ghost universe:set<set<T>> := {})
    returns (R:SetSet<T>, ghost counter_out:nat)
  ensures universe == {} ==> R.UCardinality1() == 0
  ensures R.Valid()
  ensures R.Model() == {}
  ensures R.Universe() == universe
  ensures counter_out == counter_in + CostNew_SetFamily()
{
  R := new ConcreteSetSet({}, universe);
  reveal R.UCardinality1();
  counter_out := counter_in + CostNew_SetFamily();
}

method New_SetSetSet<T(==)>(ghost counter_in:nat := 0, ghost universe:set<set<set<T>>> := {})
    returns (R:SetSetSet<T>, ghost counter_out:nat)
  ensures universe == {} ==> R.UCardinality1() == 0 && R.UCardinality2() == 0
  ensures universe == {} ==> R.UVolumeBound1() == 0 && R.UVolumeBound2() == 0
  ensures R.Valid()
  ensures R.Model() == {}
  ensures R.Universe() == universe
  ensures counter_out == counter_in + CostNew_SetFamily()
{
  R := new ConcreteSetSetSet({}, universe);
  reveal R.UCardinality1(), R.UCardinality2();
  counter_out := counter_in + CostNew_SetFamily();
}


lemma add_universe_measures_set_set<T>(before:SetSet<T>, result:SetSet<T>, element:Set<T>)
  requires result.Universe() == before.Universe() + {element.Model()}
  ensures result.UCardinality1() ==
    (if element.Cardinality() <= before.UCardinality1() then before.UCardinality1() else element.Cardinality())
{
  reveal before.UCardinality1(), result.UCardinality1();
  max_by_insert(before.Universe(), element.Model(), item => |item|);
}

lemma add_universe_measures_set_set_set<T>(before:SetSetSet<T>, result:SetSetSet<T>, element:SetSet<T>)
  requires result.Universe() == before.Universe() + {element.Model()}
  ensures result.UCardinality1() ==
    (if element.Cardinality() <= before.UCardinality1() then before.UCardinality1() else element.Cardinality())
  ensures result.UCardinality2() ==
    (if element.Cardinality1() <= before.UCardinality2() then before.UCardinality2() else element.Cardinality1())
{
  reveal before.UCardinality1(), result.UCardinality1();
  reveal before.UCardinality2(), result.UCardinality2();
  max_by_insert(before.Universe(), element.Model(), item => |item|);
  max_by_insert(before.Universe(), element.Model(), item => MaxCardinality_set(item));
}
