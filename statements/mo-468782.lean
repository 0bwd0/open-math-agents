import Mathlib

/-!
Source: https://mathoverflow.net/questions/468782

Estimate the integral of a known oscillatory weight g times a smooth f from
the values of f at a, 2a, ..., Na. Integrate g exactly on each cell and use
the right endpoint sample of f. The error is at most a times a Lipschitz
bound for f times the integral of the absolute value of g. Such a Lipschitz
bound exists on the compact interval for each smooth f.

There is no error bound based only on the given samples: for every nonzero
weight (up to null sets), any smooth input, and any prescribed integral,
another smooth input has those same samples and realizes the prescription.
The weight need only be integrable, and the formulas apply to real and
complex data. A MathOverflow comment suggested interpolation, but gave
neither an error bound nor the obstruction proved here.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_468782

open MeasureTheory Set
open scoped ContDiff NNReal

def node (a : ℝ) (j : ℕ) : ℝ := a * j

noncomputable def value {K : Type*} [RCLike K] (B : ℝ) (g f : ℝ → K) : K :=
  ∫ x in 0..B, g x * f x

noncomputable def estimate {K : Type*} [RCLike K] (a : ℝ) (N : ℕ) (g f : ℝ → K) : K :=
  ∑ j ∈ Finset.range N, (∫ x in node a j..node a (j+1), g x) * f (node a (j+1))

theorem main : ∀ (K : Type*) [RCLike K] (a : ℝ) (N : ℕ), 0 < a → 0 < N →
    ∀ g : ℝ → K, IntervalIntegrable g volume 0 (node a N) →
    ∀ f : ℝ → K, ContDiffOn ℝ ∞ f (Icc 0 (node a N)) →
    (∃ M : ℝ≥0, LipschitzOnWith M f (Icc 0 (node a N))) ∧
    (∀ M : ℝ≥0, LipschitzOnWith M f (Icc 0 (node a N)) →
      ‖value (node a N) g f - estimate a N g f‖ ≤
        (M : ℝ) * a * ∫ x in 0..node a N, ‖g x‖) ∧
    (¬ (∀ᵐ x ∂volume.restrict (Ioc 0 (node a N)), g x = 0) →
      ∀ v : K, ∃ h : ℝ → K, ContDiffOn ℝ ∞ h (Icc 0 (node a N)) ∧
        (∀ j < N, h (node a (j+1)) = f (node a (j+1))) ∧ value (node a N) g h = v) := by
  sorry

end OMA.S_mo_468782

