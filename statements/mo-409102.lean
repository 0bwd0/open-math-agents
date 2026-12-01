import Mathlib
/-! # Projection onto an absolute-value sublevel set
On the one-point probability space, L² is the real line. For F the convex indicator of [-c,c] and threshold 0,
the sublevel set is [-c,c], and clipping gives its metric projection. The
projection is 1-Lipschitz, as in the question.
Source: https://mathoverflow.net/questions/409102
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_409102
def clip (c x : ℝ) : ℝ := max (-c) (min c x)
theorem main : ∀ c : ℝ, 0 ≤ c → ∀ x : ℝ,
  |clip c x| ≤ c ∧ (∀ y : ℝ, |y| ≤ c → |clip c x-x| ≤ |y-x|) ∧
  (∀ z : ℝ, |clip c x-clip c z| ≤ |x-z|) := by sorry
end OMA.S_mo_409102