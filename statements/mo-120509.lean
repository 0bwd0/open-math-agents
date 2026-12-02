import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# A normalized wave with undefined differential entropy

Source: https://mathoverflow.net/questions/120509

Both signs of the differential-entropy integrand can have infinite integral for a
normalized wave in L²(ℝ). The construction uses diffuse and concentrated disjoint
intervals carrying the same sequence of dyadic masses.
-/

namespace OMA.S_mo_120509

open MeasureTheory
open scoped ENNReal

/-- The two parts of the signed differential entropy can both have infinite mass. -/
theorem main :
    ∃ ψ : ℝ → ℝ, Measurable ψ ∧ (∀ x, 0 ≤ ψ x) ∧
      (∫⁻ x : ℝ, ENNReal.ofReal (ψ x ^ 2)) = 1 ∧
      (∫⁻ x : ℝ, ENNReal.ofReal (-(ψ x ^ 2 * Real.log (ψ x ^ 2)))) = ∞ ∧
      (∫⁻ x : ℝ, ENNReal.ofReal (ψ x ^ 2 * Real.log (ψ x ^ 2))) = ∞ := by
  sorry

end OMA.S_mo_120509
