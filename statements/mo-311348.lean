import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Accumulated waste under periodic complete clearing

Source: https://mathoverflow.net/questions/311348

Assume independent Poisson arrivals and iid Gaussian marks as specified in the
question, with complete instantaneous clearing every period. The deterministic
calendar gives a periodic process. The time-average law samples the clearing
phase uniformly, as does the stationary model with a uniform random phase.

Here a is the positive mean number of arrivals in a period, namely rate times
period length. At uniform phase the Poisson parameter x is uniform on [0,a].
Conditioned on n arrivals and the phase, the accumulated mass is the sum of n
independent Gaussian marks. The theorem computes the resulting probability
measure with all mixture weights expressed as finite sums, including n = 0.
-/

namespace OMA.S_mo_311348

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable def mass (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x) * x ^ n / (n.factorial : ℝ)

noncomputable def ageWeight (a : ℝ) (n : ℕ) : ℝ :=
  ∫ x : ℝ in 0..a, mass n x / a

noncomputable def closedWeight (a : ℝ) (n : ℕ) : ℝ :=
  (1 - Real.exp (-a) * ∑ j ∈ Finset.range (n + 1), a ^ j / (j.factorial : ℝ)) / a

noncomputable def marks (mean : ℝ) (variance : ℝ≥0) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => marks mean variance n ∗ gaussianReal mean variance

noncomputable def observed (a mean : ℝ) (variance : ℝ≥0) : Measure ℝ :=
  Measure.sum (fun n => ENNReal.ofReal (ageWeight a n) • marks mean variance n)

theorem main : ∀ (a mean : ℝ) (variance : ℝ≥0), 0 < a →
    observed a mean variance =
      Measure.sum (fun n => ENNReal.ofReal (closedWeight a n) •
        gaussianReal ((n : ℝ) * mean) ((n : ℝ≥0) * variance)) ∧
    observed a mean variance Set.univ = 1 := by
  sorry

end OMA.S_mo_311348
