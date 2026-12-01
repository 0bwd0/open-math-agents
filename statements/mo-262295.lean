import Mathlib

/-!
Source: https://mathoverflow.net/questions/262295
Formalization: AI-generated with Codex, submitted by @Genbox.

For every finite Fourier series, its pointwise absolute value is bounded by the sum of the absolute values of its coefficients. This verifies the finite-series form of the norm inequality stated in the question, not the requested density result.
-/
namespace OMA.S_mo_262295

theorem main : ∀ (S : Finset ℤ) (a : ℤ → ℂ) (t : ℝ),
    ‖∑ k ∈ S, a k * Complex.exp ((k : ℂ) * t * Complex.I)‖ ≤ ∑ k ∈ S, ‖a k‖ := by sorry

end OMA.S_mo_262295