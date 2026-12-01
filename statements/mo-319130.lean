import Mathlib

namespace OMA.S_mo_319130

def scaledShift (q a b : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (q * p.1 - a, q * p.2 - b)

/-- A rational-center annulus reduces injectively to an origin-centered
    lattice annulus after multiplication by the nonzero denominator q.
    This gives the exact reduction for a fixed rational center; divisor bounds
    and the resulting asymptotic estimate are not formalized here.
    Source: https://mathoverflow.net/questions/319130
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (q a b : ℤ) (hq : q ≠ 0),
    Function.Injective (scaledShift q a b) ∧
    ∀ (p : ℤ × ℤ) (L U : ℝ),
      L ≤ ((p.1 : ℝ) - (a : ℝ) / q)^2 + ((p.2 : ℝ) - (b : ℝ) / q)^2 →
      ((p.1 : ℝ) - (a : ℝ) / q)^2 + ((p.2 : ℝ) - (b : ℝ) / q)^2 ≤ U →
      (q : ℝ)^2 * L ≤ ((scaledShift q a b p).1 : ℝ)^2 + ((scaledShift q a b p).2 : ℝ)^2 ∧
      ((scaledShift q a b p).1 : ℝ)^2 + ((scaledShift q a b p).2 : ℝ)^2 ≤ (q : ℝ)^2 * U := by
  sorry

end OMA.S_mo_319130
