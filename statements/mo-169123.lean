import Mathlib

/-! # Asymptotic results in unbalanced left d-regular expander graphs
https://mathoverflow.net/questions/169123
-/
namespace OMA.S_mo_169123

theorem main : ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (n k : ℕ), 1 ≤ k → 2*k ≤ n → ∀ ε : ℝ, 0 < ε → ∃ m d : ℕ, 0 < m ∧ m < n ∧ 0 < d ∧ (d:ℝ) ≤ C * Real.log ((n:ℝ)/k) / ε ∧ (m:ℝ) ≤ D * k * Real.log ((n:ℝ)/k) / ε^2 ∧ ∃ N : Fin n → Finset (Fin m), (∀ i, (N i).card = d) ∧ ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ k → (1-ε)*d*S.card < ((S.biUnion N).card : ℝ) := by sorry
end OMA.S_mo_169123
