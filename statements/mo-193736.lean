import Mathlib

/-!
# Universal property of categorical quotients
[Source](https://mathoverflow.net/questions/193736)

Given a group scheme `G` over a base scheme `S` acting on an `S`-scheme `X`,
if an orbit space quotient of `X` by `G` over `S` exists, then every
categorical quotient of `X` by `G` over `S` is an orbit space quotient.
-/

namespace OMA.S_mo_193736

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u

/-- A morphism `π : X ⟶ Y` over `S` is `G`-invariant if it equalizes the action
morphism `G ×_S X ⟶ X` and the second projection `G ×_S X ⟶ X`. -/
def IsInvariant {S : Scheme.{u}} [CartesianMonoidalCategory (Over S)]
    (G : Over S) [GrpObj G] {X Y : Over S} [ModObj G X] (π : X ⟶ Y) : Prop :=
  ModObj.smul (M := G) (X := X) ≫ π = CartesianMonoidalCategory.snd G X ≫ π

/-- A `G`-invariant morphism `π : X ⟶ Y` over `S` is a categorical quotient if every
`G`-invariant morphism `τ : X ⟶ Z` over `S` factors uniquely through `π`. -/
def IsCategoricalQuotient {S : Scheme.{u}} [CartesianMonoidalCategory (Over S)]
    (G : Over S) [GrpObj G] {X Y : Over S} [ModObj G X] (π : X ⟶ Y) : Prop :=
  IsInvariant G π ∧
    ∀ (Z : Over S) (τ : X ⟶ Z), IsInvariant G τ → ∃! ψ : Y ⟶ Z, π ≫ ψ = τ

/-- A categorical quotient `π : X ⟶ Y` over `S` is an orbit space quotient if
its geometric fibers are exactly the orbits of the geometric points of `X`. -/
def IsOrbitSpaceQuotient {S : Scheme.{u}} [CartesianMonoidalCategory (Over S)]
    (G : Over S) [GrpObj G] {X Y : Over S} [ModObj G X] (π : X ⟶ Y) : Prop :=
  IsCategoricalQuotient G π ∧
    ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (s : Scheme.Spec.obj (Opposite.op (CommRingCat.of k)) ⟶ S)
      (y : Over.mk s ⟶ Y),
      ∃ x : Over.mk s ⟶ X, ∀ x' : Over.mk s ⟶ X,
        x' ≫ π = y ↔ ∃ g : Over.mk s ⟶ G, g • x = x'

theorem main :
    ∀ {S : Scheme.{u}} [CartesianMonoidalCategory (Over S)]
      (G X : Over S) [GrpObj G] [ModObj G X],
      (∃ (Z : Over S) (τ : X ⟶ Z), IsOrbitSpaceQuotient G τ) →
      ∀ (Y : Over S) (π : X ⟶ Y),
        IsCategoricalQuotient G π → IsOrbitSpaceQuotient G π := by
  sorry

end OMA.S_mo_193736
