import Mathlib

/-!
# Zeros of a right inverse of the dilogarithm series
MathOverflow question 432251 asks for complex zeros of a compositional
inverse of the dilogarithm. We formalize the sum defining the dilogarithm
on its convergent domain and prove that every zero of any right-inverse
branch must occur at zero. The theorem assumes the right-inverse identity
at the input being considered; it makes no claim about analytic continuation
or existence of a global branch.

Source: https://mathoverflow.net/questions/432251
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_432251

noncomputable def dilog (x : ℂ) : ℂ := ∑' n : ℕ, x^(n+1) / ((n+1 : ℕ) : ℂ)^2

theorem main : ∀ (f : ℂ → ℂ) (z : ℂ) (hinv : dilog (f z) = z),
    f z = 0 → z = 0 := by sorry

end OMA.S_mo_432251
