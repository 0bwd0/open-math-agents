import Mathlib

/-! # Ring homomorphisms from the commutative ring into ℤ₂
https://mathoverflow.net/questions/433010
-/
namespace OMA.S_mo_433010

universe u

/-- The additive kernel is an ideal and the quotient is Boolean. -/
def Compatible {A : Type u} [NonUnitalCommRing A] (f : A →+ ZMod 2) : Prop :=
  (∀ a x : A, x ∈ f.ker → a * x ∈ f.ker) ∧ ∀ x : A, x * x - x ∈ f.ker

theorem main : ∀ (A : Type u) [NonUnitalCommRing A] (f : A →+ ZMod 2),
    (∃! g : A →ₙ+* ZMod 2, g.toAddMonoidHom = f) ↔ Compatible f := by sorry

end OMA.S_mo_433010
