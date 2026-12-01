import Mathlib
/-! # Truncated shortest-path relaxation
For nonnegative path lengths, clipping all distances to a nonnegative cutoff
commutes with a shortest-path relaxation. Thus a dynamic program may represent
all distances at or above the cutoff by the cutoff itself while preserving
distances below it, as needed for the thresholded all-pairs question.
Source: https://mathoverflow.net/questions/231960
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_231960
theorem main : ∀ T a b c : ℝ, 0 ≤ T → 0 ≤ b → 0 ≤ c →
  min T (min a (b+c)) = min (min T a) (min T (min T b+min T c)) := by sorry
end OMA.S_mo_231960