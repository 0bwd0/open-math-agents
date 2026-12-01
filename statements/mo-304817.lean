import Mathlib
/-! # One-dimensional lattice-direction approximation
On the one-dimensional unit sphere, when r≥1, a nonzero lattice point of
norm at most r has exactly the target direction. Thus the squared error is
zero in this special case; the zero lattice point is explicitly excluded so
normalization is defined.
Source: https://mathoverflow.net/questions/304817
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_304817
theorem main : ∀ X r : ℝ, X^2=1 → 1 ≤ r →
  ∃ z : ℤ, z ≠ 0 ∧ |(z : ℝ)| ≤ r ∧ X = (z : ℝ)/|(z : ℝ)| := by sorry
end OMA.S_mo_304817