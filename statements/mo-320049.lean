import Mathlib

/-! # How to formulate supercommutativity in a characteristic free way?
https://mathoverflow.net/questions/320049

The proposed identity uses only the ring operations and the involution, over any ring.
When two is a unit it characterizes the sign rule on the two eigenspaces.
-/
namespace OMA.S_mo_320049

def SuperIdentity {A : Type*} [Ring A] (t : A ≃+* A) : Prop :=
  ∀ x y : A, 2 * (y*x) = x*y + x*t y + t x*y - t x*t y

theorem main : ∀ {A : Type*} [Ring A] (t : A ≃+* A), Function.Involutive t →
    IsUnit (2 : A) → (SuperIdentity t ↔
      ((∀ e x : A, t e = e → e*x = x*e) ∧
       (∀ a b : A, t a = -a → t b = -b → a*b = -(b*a)))) := by sorry
end OMA.S_mo_320049
