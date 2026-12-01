import Mathlib

/-! A concrete one-hidden-layer ReLU architecture exactly represents every function x ↦ a*x+b+c*|x-t|, using four hidden units. This gives an explicit family for the network representation question; it does not characterize general deep networks.
Source: https://mathoverflow.net/questions/245607
Formalization: AI-generated with Codex, submitted by @Genbox. -/
namespace OMA.S_mo_245607
theorem main : ∀ (a b c t x : ℝ),
  a * max x 0 - a * max (-x) 0 + b + c * (max (x - t) 0 + max (t - x) 0) = a * x + b + c * |x - t| := by sorry
end OMA.S_mo_245607