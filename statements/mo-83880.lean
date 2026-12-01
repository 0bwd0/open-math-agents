import Mathlib

/-! # Rational integer solutions of a linear Diophantine equation of cyclotomic integers
https://mathoverflow.net/questions/83880

Write the entries in the basis `1,w` (take `w = i` or a primitive cube root of unity).
For a pair of lattice basis vectors the coordinate determinant is nonzero.
-/
namespace OMA.S_mo_83880

noncomputable def entry (w : ℂ) (u v : ℤ) : ℂ := u + v * w

theorem main : ∀ (w : ℂ), w.im ≠ 0 → ∀ a A b B c C : ℤ, a*B-b*A ≠ 0 →
    ((∃ x y : ℤ, entry w a A * x + entry w b B * y = entry w c C) ↔
      (a*B-b*A ∣ c*B-b*C) ∧ (a*B-b*A ∣ a*C-c*A)) := by sorry

end OMA.S_mo_83880
