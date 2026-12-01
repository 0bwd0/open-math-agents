import Mathlib

/-!
# Immersions of locally ringed spaces and locally closed image
[Source](https://mathoverflow.net/questions/316655)
-/

namespace OMA.S_mo_316655

open AlgebraicGeometry CategoryTheory

universe u

/-- A morphism of locally ringed spaces is an R-immersion if its underlying continuous map
is a topological embedding and all induced stalk maps are surjective. -/
def IsRImmersion {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) : Prop :=
  Topology.IsEmbedding f.base ∧ ∀ x : X, Function.Surjective (f.stalkMap x)

/-- A morphism of locally ringed spaces is a closed immersion if its underlying continuous map
is a closed embedding and all induced stalk maps are surjective. -/
def IsClosedImmersion {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) : Prop :=
  Topology.IsClosedEmbedding f.base ∧ ∀ x : X, Function.Surjective (f.stalkMap x)

/-- A morphism of locally ringed spaces is an immersion (in the sense of the Stacks Project)
if it factors as a closed immersion followed by an open immersion. -/
def IsImmersion {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) : Prop :=
  ∃ (U : LocallyRingedSpace.{u}) (i : X ⟶ U) (j : U ⟶ Y),
    IsClosedImmersion i ∧ LocallyRingedSpace.IsOpenImmersion j ∧ i ≫ j = f

theorem main : ∀ {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y),
    IsRImmersion f → (IsImmersion f ↔ IsLocallyClosed (Set.range f.base)) := by
  sorry

end OMA.S_mo_316655
