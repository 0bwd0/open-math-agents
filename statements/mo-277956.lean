import Mathlib

/-!
# At what point does exponential integral coincide with exponential?
[Source](https://mathoverflow.net/questions/277956)
-/

namespace OMA.S_mo_277956

open MeasureTheory Set

/-- The exponential integral `E₁(x) = ∫ t in Ioi x, exp (-t) / t` for `x > 0`. -/
noncomputable def expInt (x : ℝ) : ℝ :=
  ∫ t in Ioi x, Real.exp (-t) / t

theorem main :
    ∃ x₀ : ℝ,
      0 < x₀ ∧
      (∀ x : ℝ, 0 < x → (expInt x = Real.exp (-x) ↔ x = x₀)) ∧
      (∀ x : ℝ, 0 < x → x ≠ x₀ → x * expInt x < x₀ * expInt x₀) ∧
      (43 / 100 : ℝ) < x₀ ∧ x₀ < (44 / 100 : ℝ) := by
  sorry

end OMA.S_mo_277956
