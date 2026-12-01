import Mathlib
open MeasureTheory Set

namespace OMA.S_mo_288232

/-- For the closed 0-dimensional submanifold `W={0,1}` of the real line,
the closed multiple-nearest-point locus in MathOverflow 288232 is `{1/2}`
and has Lebesgue measure zero. The general manifold or lower-regularity
question is not asserted.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    let A : Set ℝ := {x | ∃ y ∈ ({0,1} : Set ℝ), ∃ z ∈ ({0,1} : Set ℝ),
      y ≠ z ∧ dist x y = dist x z ∧ ∀ w ∈ ({0,1} : Set ℝ), dist x y ≤ dist x w}
    closure A = {(1/2 : ℝ)} ∧ volume (closure A) = 0 := by
  sorry

end OMA.S_mo_288232