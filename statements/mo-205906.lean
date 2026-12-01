import Mathlib

/-!
The parameter choice σ = a = 1, b = λ = 0 in MO 205906 has integral 1/(4π). The endpoint x = 0 is immaterial to the integral. No general evaluation is asserted.
Source: https://mathoverflow.net/questions/205906
-/
namespace OMA.S_mo_205906
open MeasureTheory Set

theorem main :
    (1 / (2 * Real.pi)) *
      (∫ x : ℝ in Ioi 0, (x^2 * Real.exp (-x^2)) / Real.sqrt (x^2)) =
      1 / (4 * Real.pi) := by
  sorry
end OMA.S_mo_205906