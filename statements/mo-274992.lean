import Mathlib

/-!
# Rank-one kernels have at most one fixed-point direction
MathOverflow question 274992 asks for sufficient conditions under which an
integral operator has at most one nontrivial fixed point up to multiples.
For a separable rank-one kernel K(q,p)=a(q)b(p), we prove that any two fixed
points are pointwise linearly dependent. The displayed fixed-point equations
use the factored integral form; no general kernel is covered.

Source: https://mathoverflow.net/questions/274992
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_274992

theorem main : ∀ (a b f g : ℝ → ℝ) (hf : ∀ q, f q = a q * ∫ p in Set.Ioi (0:ℝ), b p * f p) (hg : ∀ q, g q = a q * ∫ p in Set.Ioi (0:ℝ), b p * g p),
    (∀ x y, f x * g y = f y * g x) ∧
    ((∃ z, g z ≠ 0) → ∃ c : ℝ, ∀ x, f x = c * g x) := by sorry

end OMA.S_mo_274992
