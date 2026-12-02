import Mathlib

/-!
# A global restriction estimate from local estimate

Source: https://mathoverflow.net/questions/243359
Asked by Matt Rosenzweig.
Credit: @evnsnclr

Does the local Fourier restriction estimate (1) imply the global estimate (2)
with the same α ≥ 0 when 1 ≤ p, q ≤ ∞, q ≤ p, and q ≤ p′?
The two estimates can have different constants.

The opening sentence is read with n positive and S a smooth embedded
hypersurface, locally the regular zero set of a smooth real-valued function.
The surface measure mentioned there does not enter (1) or (2), which integrate
over ambient sets using Lebesgue measure. The R⁻¹ neighborhood and the spatial
ball are open Euclidean neighborhoods. The subscripts on the two implicit
constants mean uniformity in R > 0, the center, and the function, with p, q,
α, and S fixed. The local test functions are smooth complex-valued functions
with compact support contained in the ball. The exponent convention is
1/∞ = 0 and p′ = (1 - 1/p)⁻¹, including the two endpoint values.

In (1) the hat is the Euclidean Fourier transform with kernel exp(-2πix·ξ).
The global estimate (2) ranges over Lᵖ inputs as in the referenced Problem
2.2(b) of Tao's notes. The hat then denotes the tempered-distribution Fourier
transform. An Lᵠ function represents its restriction to the open neighborhood
if they agree against compactly supported smooth functions there. This gives
the classical transform on integrable inputs.
Equation (3) is the suggested proof tool for the implication.

Controls for n = 1, S = {0}, p = ∞, q = 1, α = 1 used midpoint quadrature.
For f(x) = b(x/R), with b(t) = exp(1 - 1/(1 - 4t²)) on |t| < 1/2 and
zero elsewhere, the local left side was about 0.939947 at R = 1/4, 1, and 4,
against a right side of 2 with constant 2. At R = 1 the Gaussian chirps
exp(-π(L⁻² + iL⁻¹)x²) have input norm 1. Integrating the Gaussian formula
for the magnitude of their transform on (-1, 1) gave about 1.098448,
2.000035, 3.954420, and 7.902887 for L = 1, 4, 16, and 64.
-/

namespace OMA.S_mo_243359

open MeasureTheory
open scoped ContDiff ENNReal FourierTransform

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def SmoothHypersurface {n : ℕ} (S : Set (Space n)) : Prop :=
  ∀ x ∈ S, ∃ (U : Set (Space n)) (g : Space n → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
      S ∩ U = {y ∈ U | g y = 0} ∧
      ∀ y ∈ S ∩ U, fderiv ℝ g y ≠ 0

noncomputable def restrictionScale (q : ℝ≥0∞) (α C R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (C * R ^ (α - (q⁻¹).toReal))

def LocalEstimate {n : ℕ} (S : Set (Space n)) (p q : ℝ≥0∞) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (R : ℝ), 0 < R → ∀ (x₀ : Space n) (f : Space n → ℂ),
      ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Metric.ball x₀ R →
        eLpNorm (𝓕 f) q (volume.restrict (Metric.thickening R⁻¹ S)) ≤
          restrictionScale q α C R * eLpNorm f p (volume.restrict (Metric.ball x₀ R))

def GlobalEstimate {n : ℕ} (S : Set (Space n)) (p q : ℝ≥0∞) (α : ℝ)
    [Fact (1 ≤ p)] : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (R : ℝ), 0 < R → ∀ (f : Lp ℂ p (volume : Measure (Space n))),
      let U := Metric.thickening R⁻¹ S
      let μ := volume.restrict U
      ∃ g : Lp ℂ q μ,
        eLpNorm (⇑g) q μ ≤ restrictionScale q α C R * eLpNorm (⇑f) p volume ∧
        ∀ φ : SchwartzMap (Space n) ℂ, HasCompactSupport (⇑φ) → tsupport (⇑φ) ⊆ U →
          (𝓕 (Lp.toTemperedDistribution f)) φ = ∫ ξ, φ ξ * g ξ ∂μ

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (S : Set (Space n)), SmoothHypersurface S →
      ∀ (p q : ℝ≥0∞) (hp : 1 ≤ p), 1 ≤ q → ∀ (α : ℝ), 0 ≤ α →
        q ≤ p → q ≤ (1 - p⁻¹)⁻¹ →
          letI : Fact (1 ≤ p) := ⟨hp⟩
          LocalEstimate S p q α → GlobalEstimate S p q α := by
  sorry

end OMA.S_mo_243359

