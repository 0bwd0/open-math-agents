import Mathlib
/-! # When is the set of numbers represented by certain quaternary quadratic forms completely multiplicative?
https://mathoverflow.net/questions/89054

A sufficient condition: pair the primitive form [a,b,c] with the monic
form [1,b,ac] of the same discriminant, in the unscaled first summand.
-/
namespace OMA.S_mo_89054

def h (a b c B x y z w : ℤ) : ℤ :=
  (x^2 + b*x*y + a*c*y^2) + B*(a*z^2 + b*z*w + c*w^2)

def represented (a b c B n : ℤ) : Prop := ∃ x y z w : ℤ, h a b c B x y z w = n

theorem main : ∀ a b c B : ℤ, 0 < a → b^2 < 4*a*c → IsCoprime (Int.gcd a b : ℤ) c → 1 ≤ B →
    ∀ m n : ℤ, represented a b c B m → represented a b c B n → represented a b c B (m*n) := by sorry
end OMA.S_mo_89054
