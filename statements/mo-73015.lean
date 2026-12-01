import Mathlib
/-! # Taylor approximation of a function of a random variable
https://mathoverflow.net/questions/73015 -/
namespace OMA.S_mo_73015
open MeasureTheory
noncomputable def quadratic (g : ℝ → ℝ) (m x : ℝ) : ℝ :=
  g m + deriv g m * (x-m) + iteratedDeriv 2 g m / 2 * (x-m)^2

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (g : ℝ → ℝ) (M : ℝ), Integrable X μ → ContDiff ℝ 3 g →
    (∀ x, |iteratedDeriv 3 g x| ≤ M) →
    let m := ∫ ω, X ω ∂μ
    Integrable (fun ω => |X ω - m|^3) μ →
    Integrable (fun ω => quadratic g m (X ω)) μ →
    |(∫ ω, g (X ω) ∂μ) - (∫ ω, quadratic g m (X ω) ∂μ)| ≤
      M / 6 * ∫ ω, |X ω - m|^3 ∂μ := by sorry
end OMA.S_mo_73015
