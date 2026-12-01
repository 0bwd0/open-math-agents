import Mathlib

namespace OMA.S_mo_326427

/-- For one variable, degree at most one and integer height H ≥ 1, the
    integer a = H + 1 makes every nonzero permitted polynomial have absolute
    value at least 1, while the permitted constant 1 attains 1. This uses
    integer evaluation; the complex-valued minimum and higher degrees are not
    formalized.
    Source: https://mathoverflow.net/questions/326427
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ H : ℤ, 1 ≤ H →
    (∀ u v : ℤ, |u| ≤ H → |v| ≤ H → (u ≠ 0 ∨ v ≠ 0) →
      1 ≤ |(Polynomial.C u + Polynomial.C v * Polynomial.X).eval (H + 1)|) ∧
    |(Polynomial.C (1 : ℤ)).eval (H + 1)| = 1 := by
  sorry

end OMA.S_mo_326427