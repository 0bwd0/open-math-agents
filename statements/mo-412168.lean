import Mathlib

/-! # An addition theorem for three functions similar to sin,cos and sinh,cosh and one / some questions?
https://mathoverflow.net/questions/412168

Rational values question: each of the three functions attains every rational value greater than one, even on the positive real axis.
-/
namespace OMA.S_mo_412168

noncomputable def t (k : Fin 3) (x : ℂ) : ℂ :=
  ∑' n : ℕ, x ^ (3*n+k.val) / ((3*n+k.val).factorial : ℂ)

theorem main : ∀ (k : Fin 3) (q : ℚ), 1 < q → ∃ x : ℝ, 0 < x ∧ t k (x : ℂ) = (q : ℂ) := by sorry

end OMA.S_mo_412168
