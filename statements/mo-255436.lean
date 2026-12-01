import Mathlib
/-! # Covariance of censored/clipped Gaussians
https://mathoverflow.net/questions/255436
-/
namespace OMA.S_mo_255436
open MeasureTheory ProbabilityTheory
noncomputable def clip (x τ : ℝ) := max (-τ) (min x τ)
/-- A large-threshold error estimate around the original covariance, with a free
positive exponential-moment parameter. No joint normality is required. -/
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (v w : NNReal) (α τ t : ℝ),
    HasLaw X (gaussianReal 0 v) P → HasLaw Y (gaussianReal 0 w) P →
    (∫ z, X z * Y z ∂P) = α → 0 ≤ τ → 0 < t →
    |(∫ z, clip (X z) τ * clip (Y z) τ ∂P) - α| ≤
      2 * (2 * Real.exp ((3*t)^2 * v / 2) + 2 * Real.exp ((3*t)^2 * w / 2)) /
        (t^2 * Real.exp (t*τ)) := by sorry
end OMA.S_mo_255436
