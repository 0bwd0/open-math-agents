import Mathlib

namespace OMA.S_mo_207421

/-- At a parameter where the determinant is nonzero, the line and its
    parameter derivative have exactly one common point, given by Cramer's
    rule. This establishes the pointwise envelope equations, without claiming
    additional regularity of the resulting envelope curve.
    Source: https://mathoverflow.net/questions/207421
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (a b c ap bp cp : ℝ) (h : a * bp - ap * b ≠ 0),
    ∃! p : ℝ × ℝ, a * p.1 + b * p.2 + c = 0 ∧
      ap * p.1 + bp * p.2 + cp = 0 := by
  sorry

end OMA.S_mo_207421
