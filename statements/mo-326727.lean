import Mathlib
/-! # Product of values of a matrix-valued function over S¹
https://mathoverflow.net/questions/326727

A sufficient condition is a common eigenline with uniform expansion on the circle.
-/
namespace OMA.S_mo_326727
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
noncomputable def value {d : ℕ} (p : Matrix (Fin d) (Fin d) (LaurentPolynomial ℂ)) (z : ℂˣ) : Mat d := fun i j => LaurentPolynomial.eval₂ (RingHom.id ℂ) z (p i j)
noncomputable def root (n k : ℕ) : ℂˣ := Units.mk0 (Complex.exp ((2 * Real.pi * k / n : ℂ) * Complex.I)) (Complex.exp_ne_zero _)
noncomputable def partialProd {d : ℕ} (p : Matrix (Fin d) (Fin d) (LaurentPolynomial ℂ)) (n : ℕ) : ℕ → Mat d
  | 0 => 1
  | k+1 => value p (root n k) * partialProd p n k
theorem main : ∀ (d : ℕ), 2 ≤ d → ∀ (p : Matrix (Fin d) (Fin d) (LaurentPolynomial ℂ)),
    (∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 → IsUnit (value p z)) →
    ∀ (v : Fin d → ℂ), v ≠ 0 → ∀ (r : NNReal), 1 < r →
    (∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 → ∃ a : ℂ, r ≤ ‖a‖₊ ∧ (value p z).mulVec v = a • v) →
    ∀ n : ℕ, 0 < n → (r : ENNReal)^n ≤ spectralRadius ℂ (partialProd p n n) := by sorry
end OMA.S_mo_326727
