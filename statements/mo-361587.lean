import Mathlib
/-! # Snowflake embedding for two points
For two real points, one real coordinate suffices to realize the prescribed
snowflake distance: the squared distance of the two constructed points is
|x-y|^δ. If the original points differ, so do the constructed points.
This is the n=2 case of the dimension question.
Source: https://mathoverflow.net/questions/361587
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_361587
theorem main : ∀ (x y δ : ℝ), 0 < δ → δ < 1 →
  ∃ u v : ℝ, (u-v)^2 = |x-y|^δ ∧ (x ≠ y → u ≠ v) := by sorry
end OMA.S_mo_361587