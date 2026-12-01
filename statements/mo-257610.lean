import Mathlib
/-!
# Points and the generic prime of the affine line
For a one-dimensional torus, the coefficient ring is ℂ[u]. Evaluation
at a complex number gives a maximal ideal, but the full prime spectrum
also contains the zero ideal, which is not the evaluation ideal of any
complex number. This clarifies the distinction in the question between
Spec ℂ[u] and the complex points of the Lie algebra.
Source: https://mathoverflow.net/questions/257610
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_257610

theorem main : (⊥ : Ideal (Polynomial ℂ)).IsPrime ∧
  (∀ z : ℂ, (RingHom.ker (Polynomial.evalRingHom z)).IsMaximal ∧
    (⊥ : Ideal (Polynomial ℂ)) ≠ RingHom.ker (Polynomial.evalRingHom z)) := by sorry
end OMA.S_mo_257610