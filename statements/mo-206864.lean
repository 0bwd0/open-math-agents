import Mathlib

/-!
# Uniformly continuity over Nemytskii functional in $D^{1,2}(\mathbb{R}^N)$
[Source](https://mathoverflow.net/questions/206864)
-/

namespace OMA.S_mo_206864

open MeasureTheory

/-- The homogeneous Sobolev $D^{1,2}(\mathbb{R}^N)$ norm on functions `ℝ^N → ℝ`. -/
noncomputable def d12Norm {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  Real.sqrt (∫ x, ‖fderiv ℝ u x‖ ^ 2)

/-- The Nemytskii integral functional `G(u) = ∫ F(x, u(x)) dx`. -/
noncomputable def nemytskii {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  ∫ x, F x (u x)

theorem main : ∀ (N : ℕ), 3 ≤ N →
    ∃ (F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ),
      (∀ x, Continuous (F x)) ∧
      (∀ t, Measurable (fun x => F x t)) ∧
      (∀ x t, |F x t| ≤ |t| ^ ((2 * (N : ℝ)) / ((N : ℝ) - 2))) ∧
      ∃ M > 0, ∃ ε > 0, ∀ δ > 0,
        ∃ u v : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧
          ContDiff ℝ (⊤ : ℕ∞) v ∧ HasCompactSupport v ∧
          d12Norm u ≤ M ∧ d12Norm v ≤ M ∧ d12Norm (u - v) < δ ∧
          ε ≤ |nemytskii F u - nemytskii F v| := by
  sorry

end OMA.S_mo_206864
