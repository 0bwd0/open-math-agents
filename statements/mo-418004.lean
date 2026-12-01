import Mathlib

/-! # Approximating a uniformly elliptic function of bounded variation by Lipschitz functions
https://mathoverflow.net/questions/418004

A counterexample in dimension one suffices: identifying a one-by-one matrix with
its entry, the ellipticity inequality is `C * ξ^2 ≤ (σ x * ξ)^2`.
-/
namespace OMA.S_mo_418004
open Filter MeasureTheory Set Topology

theorem main : ∃ σ : ℝ → ℝ, BoundedVariationOn σ univ ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x ξ : ℝ, C * ξ^2 ≤ (σ x * ξ)^2) ∧
    ¬ ∃ (s : ℕ → ℝ → ℝ) (c : ℝ), 0 < c ∧
      (∀ n, LocallyLipschitz (s n)) ∧
      (∀ n (x ξ : ℝ), c * ξ^2 ≤ (s n x * ξ)^2) ∧
      Tendsto (fun n => volume {x | s n x ≠ σ x}) atTop (𝓝 0) := by sorry
end OMA.S_mo_418004
