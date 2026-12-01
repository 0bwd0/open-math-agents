import Mathlib

/-! # Perron Frobenius with one negative pair of entries
https://mathoverflow.net/questions/92732

Sufficient entry tests: a common positive row sum and a strictly positive matrix square. -/
namespace OMA.S_mo_92732

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n), p ≠ q →
    A.IsSymm → A p q < 0 → A q p < 0 →
    (∀ i j, (i, j) ≠ (p, q) → (i, j) ≠ (q, p) → 0 < A i j) →
    ∀ r : ℝ, 0 < r → (∀ i, ∑ j, A i j = r) → (∀ i j, 0 < (A * A) i j) →
    ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ A.mulVec v = r • v ∧
      ∀ (μ : ℝ) (w : Fin n → ℝ), w ≠ 0 → A.mulVec w = μ • w →
        (μ = r ∧ ∃ c : ℝ, w = c • v) ∨ |μ| < r := by sorry
end OMA.S_mo_92732
