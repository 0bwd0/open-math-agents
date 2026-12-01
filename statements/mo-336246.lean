import Mathlib

/-!
# Subsegments of a minimizing metric path

If a path segment has endpoint distance c−a and its two subsegments have
length bounds b−a and c−b, then both subsegments attain their corresponding
distances. This is the metric step behind restricting a global minimizing
geodesic to local pieces; it does not construct geodesics on a manifold.

Source: https://mathoverflow.net/questions/336246
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_336246

theorem main : ∀ (M : Type*) [MetricSpace M] (p q r : M) (a b c : ℝ),
  dist p q ≤ b-a → dist q r ≤ c-b → dist p r = c-a →
  dist p q = b-a ∧ dist q r = c-b := by sorry

end OMA.S_mo_336246