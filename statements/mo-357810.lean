import Mathlib

/-!
Source: https://mathoverflow.net/questions/357810
Formalization: AI-generated with Codex, submitted by @Genbox.

When p=0, every jump of the walk is downward. A nondecreasing jump count
can be zero at some time s≥t exactly when it is zero at t. The zero mass
of a Poisson distribution of rate t is exp(−t). This gives the event and
one-time distribution calculation; a Poisson process is not constructed.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_357810

theorem main :
    (∀ N : ℝ≥0 → ℕ, Monotone N → ∀ t : ℝ≥0,
      (∃ s, t ≤ s ∧ N s = 0) ↔ N t = 0) ∧
    (∀ t : ℝ≥0, (poissonMeasure t).real {0} = Real.exp (-(t : ℝ))) := by
  sorry

end OMA.S_mo_357810