import Mathlib
/-! # In what algebraic categories do finitely presentable objects form a dense cogenerator?
https://mathoverflow.net/questions/458697

For commutative rings even an arbitrary cardinal-bounded collection of test rings
(e.g. a small family, or the finitely presented rings) fails to separate maps.
-/
namespace OMA.S_mo_458697
open CategoryTheory
universe u
 theorem main : ∀ (κ : Cardinal.{u}), ∃ (A B : CommRingCat.{u}) (f g : A ⟶ B),
    f ≠ g ∧ ∀ (T : CommRingCat.{u}), Cardinal.mk T ≤ κ → ∀ (h : B ⟶ T), f ≫ h = g ≫ h := by sorry
end OMA.S_mo_458697
