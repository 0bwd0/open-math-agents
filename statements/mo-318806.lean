import Mathlib
/-! # Are there continuous-time stochastic processes with discontinuous transition probabilities?
https://mathoverflow.net/questions/318806

A clocked binary output toggles on every unit-time clock edge. The sample point
is its random initial bit. We observe the output in continuous time.
-/
namespace OMA.S_mo_318806
open MeasureTheory
noncomputable def transition (μ : Measure Bool) (X : ℝ → Bool → Bool) (t : ℝ) : ℝ :=
  μ.real {b | X 0 b = true ∧ X t b = true} / μ.real {b | X 0 b = true}

theorem main : ∀ (μ : Measure Bool) [IsProbabilityMeasure μ],
    0 < μ.real {true} → 0 < μ.real {false} →
    ∃ X : ℝ → Bool → Bool, (∀ t, Measurable (X t)) ∧
      (∀ t b, X t b = if ⌊t⌋ % 2 = 0 then b else !b) ∧
      {t : ℝ | 0 < t ∧ ¬ ContinuousAt (transition μ X) t}.Infinite := by sorry
end OMA.S_mo_318806
