import Mathlib

/-! # Optimization over space of probability measures
https://mathoverflow.net/questions/221017

A solvable class of the moment programs: on a compact interval, if all the
fixed costs are concave, an optimal probability is a mixture of the endpoints.
-/
namespace OMA.S_mo_221017
open MeasureTheory Set

noncomputable def mix (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1-p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1

def feasible {k : ℕ} (c : Fin k → ℝ → ℝ) (f : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) ∧ Integrable f μ ∧
    ∀ i, Integrable (c i) μ ∧ (∫ x, c i x ∂μ) ≤ 0

theorem main : ∀ (k : ℕ) (c : Fin k → ℝ → ℝ) (f : ℝ → ℝ),
    ConcaveOn ℝ (Icc 0 1) f → (∀ i, ConcaveOn ℝ (Icc 0 1) (c i)) →
    (∃ μ : Measure ℝ, feasible c f μ) → ∃ p ∈ Icc (0:ℝ) 1, feasible c f (mix p) ∧
    ∀ μ, feasible c f μ → (∫ x, f x ∂mix p) ≤ ∫ x, f x ∂μ := by sorry
end OMA.S_mo_221017
