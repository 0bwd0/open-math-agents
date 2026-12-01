import Mathlib

/-!
# Projective objects for compact po-spaces
[Source](https://mathoverflow.net/questions/364032)

Characterization of the projective objects in the category `KPoSp` of compact pospaces
(compact spaces equipped with a closed partial order) and increasing continuous maps:
an object `X` is projective in `KPoSp` if and only if `X` is extremally disconnected
and its partial order is discrete (i.e., `x ≤ y → x = y`).
-/

namespace OMA.S_mo_364032

open CategoryTheory

universe u

/-- A compact pospace: a compact topological space equipped with a closed partial order. -/
structure KPoSp where
  carrier : Type u
  topologicalSpace : TopologicalSpace carrier
  compactSpace : CompactSpace carrier
  partialOrder : PartialOrder carrier
  orderClosedTopology : OrderClosedTopology carrier

instance (X : KPoSp.{u}) : TopologicalSpace X.carrier := X.topologicalSpace
instance (X : KPoSp.{u}) : CompactSpace X.carrier := X.compactSpace
instance (X : KPoSp.{u}) : PartialOrder X.carrier := X.partialOrder
instance (X : KPoSp.{u}) : OrderClosedTopology X.carrier := X.orderClosedTopology

/-- A morphism of compact pospaces: a continuous monotone map. -/
structure KPoSpHom (X Y : KPoSp.{u}) where
  toFun : X.carrier → Y.carrier
  continuous_toFun : Continuous toFun
  monotone_toFun : Monotone toFun

instance : Category.{u} KPoSp.{u} where
  Hom X Y := KPoSpHom X Y
  id _ := ⟨id, continuous_id, monotone_id⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.continuous_toFun.comp f.continuous_toFun,
    g.monotone_toFun.comp f.monotone_toFun⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem main : ∀ (X : KPoSp.{u}),
    Projective X ↔ ExtremallyDisconnected X.carrier ∧ ∀ x y : X.carrier, x ≤ y → x = y := by
  sorry

end OMA.S_mo_364032
