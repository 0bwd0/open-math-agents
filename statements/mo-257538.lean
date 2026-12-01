import Mathlib
/-! # Continuity (and possibly smoothness) of a multivariable powerseries with positive coefficients bounded on a curve
https://mathoverflow.net/questions/257538
-/
namespace OMA.S_mo_257538
open Set
open scoped ContDiff
noncomputable def term {n : ℕ} (c : ℕ → ℝ) (d : ℕ → Fin n → ℕ) (x : Fin n → ℝ) (k : ℕ) : ℝ := c k * ∏ i, x i ^ d k i

theorem main : ∀ (n m : ℕ), 0 < m → m < n → ∀ (c : ℕ → ℝ) (d : ℕ → Fin n → ℕ),
    (∀ k, 0 < c k) → Function.Injective d → ∀ (γ : ℝ → Fin n → ℝ) (v : ℝ → ℝ),
    ContDiffOn ℝ ∞ γ (Icc 0 1) →
    (∀ i, γ 0 i = (if i.val < m then 1 else 0) ∧ γ 1 i = (if i.val < m then 0 else 1)) →
    (∀ t ∈ Ioo 0 1, ∀ i, γ t i ∈ Ico 0 1) →
    (∀ t ∈ Icc 0 1, HasSum (term c d (γ t)) (v t) ∧ v t < 1) →
    (∃ a ∈ Ioo 0 1, ∀ t ∈ Icc 0 a, v t = 0) → v 1 = 0 →
    (∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ ∀ t ∈ Icc a b, 0 < v t) →
    ContinuousOn v (Icc 0 1) := by sorry
end OMA.S_mo_257538
