import Mathlib
/-! # Weighted sum of standard Brownian bridges
https://mathoverflow.net/questions/272682 -/
namespace OMA.S_mo_272682
open MeasureTheory ProbabilityTheory
abbrev Time := Set.Icc (0 : ℝ) 1
noncomputable def weighted {Ω : Type*} {n : ℕ} (B : Fin n → Time → Ω → ℝ) (w : Fin n → Time → ℝ) (t : Time) (ω : Ω) : ℝ := ∑ j, w j t * B j t ω
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ), 0 < n → ∀ (B : Fin n → Time → Ω → ℝ) (w : Fin n → Time → ℝ), (∀ j t, 0 < w j t) → (∀ j, IsGaussianProcess (B j) μ) → (∀ j t, ∫ ω, B j t ω ∂μ = 0) → (∀ j (s t : Time), covariance (B j s) (B j t) μ = min (s : ℝ) t - s * (t : ℝ)) → iIndepFun (fun j ω t => B j t ω) μ → (∀ t, ∫ ω, weighted B w t ω ∂μ = 0) ∧ (∀ s t : Time, covariance (weighted B w s) (weighted B w t) μ = (min (s : ℝ) t - s * (t : ℝ)) * ∑ j, w j s * w j t) := by sorry
end OMA.S_mo_272682
