import Mathlib

/-!
# A sign-pattern reformulation of the quadratic constraints

For either family of coordinate differences in the question, equality of
all pairwise squares is equivalent to the existence of a common nonnegative
magnitude, with each difference equal to that magnitude or its negative.
The index set is assumed nonempty. This reformulates the constraints; it
does not solve the overall least-squares optimization.

Source: https://mathoverflow.net/questions/209080
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_209080

theorem main : ∀ (ι : Type) [Nonempty ι] (d : ι → ℝ),
  (∀ i j, (d i)^2 = (d j)^2) ↔
  ∃ r : ℝ, 0 ≤ r ∧ ∀ i, d i = r ∨ d i = -r := by sorry

end OMA.S_mo_209080