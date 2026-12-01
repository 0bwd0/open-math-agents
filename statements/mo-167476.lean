import Mathlib

/-! # Hilbert Schmidt Operators and the Conditional Expectation Operator
https://mathoverflow.net/questions/167476

A sufficient condition in the additive independent error model: bounded ranges of
signal and error, and a bounded error density. No lower bound on the observation
density is required. -/
namespace OMA.S_mo_167476
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable def obs (p u : ℝ → ℝ≥0∞) (w : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, p x * u (w - x)
noncomputable def kernelEnergy (p u : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ w, ∫⁻ x, (u (w-x) / obs p u w)^2 * p x * obs p u w

theorem main : ∀ (p u : ℝ → ℝ≥0∞), Measurable p → Measurable u →
    (∫⁻ x, p x) = 1 → (∫⁻ z, u z) = 1 →
    ∀ (a b c d : ℝ) (M : ℝ≥0), a < b → c < d →
    (∀ x ∉ Icc a b, p x = 0) → (∀ z ∉ Icc c d, u z = 0) →
    (∀ z, u z ≤ M) →
    kernelEnergy p u ≤ (M : ℝ≥0∞) * ENNReal.ofReal ((b+d)-(a+c)) ∧
    kernelEnergy p u < ∞ := by sorry
end OMA.S_mo_167476
