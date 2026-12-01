import Mathlib

/-! # Convolution between normal distribution and the maximum over m Gaussian draws

https://mathoverflow.net/questions/437064

Here `v` is the variance. Factoring out the Gaussian dependence on the lag
leaves a fixed Gaussian integration weight. This also yields an asymptotic
approximation with relative error tending to zero at large positive lag.
-/
namespace OMA.S_mo_437064
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable def maximumDensity (m : ℕ) (v : NNReal) (w : ℝ) : ℝ :=
  m * gaussianPDFReal 0 v w * (cdf (gaussianReal 0 v) w) ^ (m-1)

noncomputable def convolution (m : ℕ) (v : NNReal) (d : ℝ) : ℝ :=
  ∫ x : ℝ, gaussianPDFReal 0 v x * maximumDensity m v (x+d)

noncomputable def prefactor (m : ℕ) (v : NNReal) (d : ℝ) : ℝ :=
  (m : ℝ) * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ^ 2 * Real.exp (-d^2 / (4*v))

theorem main : ∀ (m : ℕ) (v : NNReal), 1 ≤ m → 0 < v →
    (∀ d : ℝ, convolution m v d = prefactor m v d *
      ∫ t : ℝ, Real.exp (-(v : ℝ)⁻¹ * t^2) * (cdf (gaussianReal 0 v) (t+d/2)) ^ (m-1)) ∧
    Tendsto (fun d : ℝ => convolution m v d /
      (prefactor m v d * Real.sqrt (Real.pi * v))) atTop (𝓝 1) := by sorry

end OMA.S_mo_437064
