import Mathlib

/-! # Numerical method with rational nodes and weights to compute exact value of definite integral?
https://mathoverflow.net/questions/454227 -/
namespace OMA.S_mo_454227

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ a b : ℚ, a < b →
    ∃ m : ℕ, 0 < m ∧ m ≤ 2 * (n / 2) ∧ ∃ x w : Fin m → ℚ,
      (∀ i, a ≤ x i ∧ x i ≤ b) ∧ ∀ p : Polynomial ℚ, p.natDegree ≤ n →
        (∫ t : ℝ in (a : ℝ)..(b : ℝ), p.eval₂ (algebraMap ℚ ℝ) t) =
          ((∑ i, w i * p.eval (x i) : ℚ) : ℝ) := by sorry
end OMA.S_mo_454227
