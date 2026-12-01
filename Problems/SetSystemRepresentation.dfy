include "SetSystem.dfy"
include "../Collections/Set.dfy"
include "../Arithmetic/PolynomialBounds.dfy"

// Instrumented Set Cover and Hitting Set instances.
datatype SetSystemInstance<T(==)> = SetSystemInstance(universe:Set<T>, sets:SetSet<T>, k:nat)
{
  ghost function Model():SetSystemModel<T>
  { SetSystemModel(universe.Model(), sets.Model(), k) }

  ghost function Size(weight:T -> nat):nat
  { 1+universe.Size(weight)+sets.Size(weight)+NatBits(k) }

  ghost function {:opaque} SizeBound(weight:T -> nat):(size:nat)
    ensures universe.SizeBound(weight) <= size
    ensures sets.SizeBound(weight) <= size && NatBits(k) <= size
    ensures Size(weight) <= size
  { 1+universe.SizeBound(weight)+sets.SizeBound(weight)+NatBits(k) }
}

type SetCoverSetInstance<T(==)> = SetSystemSetInstance<T>
type HittingSetSetInstance<T(==)> = SetSystemSetInstance<T>

// Instrumented Set Cover and Hitting Set instances with set-valued labels.
datatype SetSystemSetInstance<T(==)> = SetSystemSetInstance(universe:SetSet<T>, sets:SetSetSet<T>, k:nat)
{
  ghost function Model():SetSystemModel<set<T>>
  { SetSystemModel(universe.Model(), sets.Model(), k) }

  ghost function Size(weight:T -> nat):nat
  { 1+universe.Size(weight)+sets.Size(weight)+NatBits(k) }

  ghost function {:opaque} SizeBound(weight:T -> nat):(size:nat)
    ensures universe.SizeBound(weight) <= size
    ensures sets.SizeBound(weight) <= size && NatBits(k) <= size
    ensures Size(weight) <= size
  { 1+universe.SizeBound(weight)+sets.SizeBound(weight)+NatBits(k) }
}

ghost function SetCoverInputSize<T>(instance:SetSystemInstance<T>, certificate:SetSet<T>, weight:T -> nat):nat
{ instance.Size(weight)+certificate.Size(weight) }

// Count the entire supplied certificate, including labels outside the instance.
ghost function {:opaque} SetCoverInputSizeBound<T>(instance:SetSystemInstance<T>, certificate:SetSet<T>, weight:T -> nat):(size:nat)
  ensures instance.SizeBound(weight) <= size && certificate.SizeBound(weight) <= size
  ensures SetCoverInputSize(instance, certificate, weight) <= size
{
  instance.SizeBound(weight)+certificate.SizeBound(weight)
}

ghost function HittingSetInputSize<T>(instance:SetSystemInstance<T>, certificate:Set<T>, weight:T -> nat):nat
{ instance.Size(weight)+certificate.Size(weight) }

// Count the entire supplied certificate, including labels outside the instance.
ghost function {:opaque} HittingSetInputSizeBound<T>(
    instance:SetSystemInstance<T>, certificate:Set<T>, weight:T -> nat):(size:nat)
  ensures instance.SizeBound(weight) <= size && certificate.SizeBound(weight) <= size
  ensures HittingSetInputSize(instance, certificate, weight) <= size
{
  instance.SizeBound(weight)+certificate.SizeBound(weight)
}

// Shared bridge from the representation bound to the exact instance size.
lemma set_system_instance_size_bound_polynomial<T>(instance:SetSystemInstance<T>, weight:T -> nat)
  ensures var input := instance.Size(weight);
    input <= instance.SizeBound(weight) <= 12*NatPower(input+1, 3)
{
  var U, S, k := instance.universe, instance.sets, instance.k;
  var input := instance.Size(weight);
  weighted_monomial_bound(U.Size(weight)+1, input, 2, 3, 4);
  weighted_monomial_bound(S.Size(weight)+1, input, 3, 3, 7);
  weighted_monomial_bound(1+NatBits(k), input, 1, 3, 1);
  reveal instance.SizeBound();
}

lemma set_system_set_instance_size_bound_polynomial<T>(instance:SetSystemSetInstance<T>, weight:T -> nat)
  ensures var size := instance.Size(weight);
    size <= instance.SizeBound(weight) <= 18*NatPower(size+1, 4)
{
  var size := instance.Size(weight);
  weighted_monomial_bound(instance.universe.Size(weight)+1, size, 3, 4, 7);
  weighted_monomial_bound(instance.sets.Size(weight)+1, size, 4, 4, 10);
  weighted_monomial_bound(1+NatBits(instance.k), size, 1, 4, 1);
  reveal instance.SizeBound();
}
