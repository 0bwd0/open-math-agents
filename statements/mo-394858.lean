import Mathlib
/-! # Approximations of algebraic numbers and Schmidt subspace theorem
https://mathoverflow.net/questions/394858
-/
namespace OMA.S_mo_394858

theorem main : ∀ (n : ℕ), 0 < n → ∀ (a : Fin n → ℝ), LinearIndependent ℚ a →
  (∀ i, IsAlgebraic ℚ (a i)) → ∀ ε : ℝ, 0 < ε →
  {r : Fin n → ℚ | ∃ q : ℕ, 0 < q ∧ ∃ p : Fin n → ℤ,
    ∀ i, r i = (p i : ℚ) / q ∧ |a i - (r i : ℝ)| ≤ 1 / (q : ℝ) ^ (1 + 1 / (n : ℝ) + ε)}.Finite := by sorry
end OMA.S_mo_394858
