import Mathlib

/-!
# A packing bound for three points

In any metric space, if three points are each within R of one of two
centers, two of the points are at distance at most 2R. This is the packing
step behind a two-approximation by farthest-first selection for the
three-vertex max-min distance problem. The exact algorithmic complexity and
optimal solution are not asserted.

Source: https://mathoverflow.net/questions/400713
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_400713

theorem main : ∀ {M : Type*} [MetricSpace M] (a b p q r : M) (R : ℝ),
  min (dist a p) (dist b p) ≤ R → min (dist a q) (dist b q) ≤ R →
  min (dist a r) (dist b r) ≤ R →
  min (dist p q) (min (dist p r) (dist q r)) ≤ 2*R := by sorry

end OMA.S_mo_400713