import Mathlib
/-! # Maximization of specific Likelihood function
https://mathoverflow.net/questions/48026 -/
namespace OMA.S_mo_48026
noncomputable def L {m k : ℕ} (a : Fin m → ℝ) (b : Fin k → ℝ) (s : ℝ) : ℝ :=
  (∏ i, Real.exp (-(a i / s))) * ∏ j, (1 - Real.exp (-(b j / s)))
noncomputable def tailScore {k : ℕ} (b : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∑ j, b j / (Real.exp (b j * x) - 1)
theorem main : ∀ (m k : ℕ) (a : Fin m → ℝ) (b : Fin k → ℝ),
  0 < m + k → (∀ i, 0 < a i) → (∀ j, 0 < b j) →
  (0 < m → 0 < k → StrictAntiOn (tailScore b) (Set.Ioi 0) ∧
    ∃ x > 0, tailScore b x = ∑ i, a i ∧
      ∀ s > 0, s ≠ 1 / x → L a b s < L a b (1 / x)) ∧
  (m = 0 → StrictAntiOn (L a b) (Set.Ioi 0)) ∧
  (k = 0 → StrictMonoOn (L a b) (Set.Ioi 0)) := by sorry
end OMA.S_mo_48026
