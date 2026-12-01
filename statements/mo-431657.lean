import Mathlib

/-! # Least squares problem with left and right unknowns
https://mathoverflow.net/questions/431657 -/
namespace OMA.S_mo_431657

noncomputable def loss {n k l : ℕ} (b : Fin n → ℝ) (A : Fin n → Matrix (Fin k) (Fin l) ℝ)
    (x : Fin k → ℝ) (y : Fin l → ℝ) : ℝ :=
  ∑ i, (b i - ∑ p, ∑ q, x p * A i p q * y q)^2

/-- A necessary existence assertion for a general formula returning a minimizer. -/
theorem main : ∀ (n k l : ℕ), 0 < k → 0 < l → k + l < n →
    ∀ (b : Fin n → ℝ) (A : Fin n → Matrix (Fin k) (Fin l) ℝ),
      ∃ x y, ∀ u v, loss b A x y ≤ loss b A u v := by sorry

end OMA.S_mo_431657
