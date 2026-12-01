import Mathlib

/-! # Categorical description of Strict surjections
https://mathoverflow.net/questions/492863
-/
namespace OMA.S_mo_492863
open CategoryTheory
universe u

/-- No base change to a nontrivial test domain is mono. The test domains used are those admitting two distinct parallel maps out. -/
def StrictCover {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ (T : C) (t : T ⟶ Y) (D : C) (a b : T ⟶ D), a ≠ b →
    ∃ (S : C) (p : S ⟶ T) (i j : S ⟶ X), i ≫ f = p ≫ t ∧ j ≫ f = p ≫ t ∧ i ≠ j

theorem main : ∀ (G : Type u) [Group G] (X Y : Action (Type u) G) (f : X ⟶ Y),
    StrictCover f ↔ ∀ y : Y.V, ∃ x z : X.V, f.hom x = y ∧ f.hom z = y ∧ x ≠ z := by sorry
end OMA.S_mo_492863
