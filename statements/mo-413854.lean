import Mathlib
/-! # Domain of the Friedrichs extension: critical weighted cutoff problem
https://mathoverflow.net/questions/413854

We use the final, weighted-energy formulation at the double root. The outer
radius where the cutoff is already one shrinks to zero as well.
-/
namespace OMA.S_mo_413854
open MeasureTheory Set Filter Topology
open scoped ContDiff

theorem main : ∀ (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ → (∀ x, ψ x ∈ Icc 0 1) →
    (∀ x ≤ 0, ψ x = 0) → (∀ x ≥ 1, ψ x = 1) →
    ∃ (p : ℕ → ℝ → ℝ) (a b : ℕ → ℝ),
      (∀ n, 0 < a n ∧ a n < b n ∧ b n ≤ 1) ∧ Tendsto b atTop (𝓝 0) ∧
      (∀ n, ContDiffOn ℝ ∞ (p n) (Ioi 0) ∧ (∀ r > 0, p n r ∈ Icc 0 1) ∧
        (∀ r ∈ Ioc 0 (a n), p n r = 0) ∧ (∀ r ≥ b n, p n r = 1)) ∧
      Tendsto (fun n => ∫ r in Ioi (0 : ℝ), (deriv (p n) r)^2 * r) atTop (𝓝 0) := by sorry
end OMA.S_mo_413854
