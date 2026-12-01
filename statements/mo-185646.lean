import Mathlib
/-! # Is a parametric subvariety singular?
Source: https://mathoverflow.net/questions/185646

The off-diagonal double-point locus is the projection of the affine system
with auxiliary coordinates u and the one additional equation u·(s-t)=1.
We state equality on field-valued points (as a pointwise iff).
-/
namespace OMA.S_mo_185646

theorem main : ∀ (K : Type*) [Field K] (k n : ℕ)
    (f : Fin (2*n) → MvPolynomial (Fin k) K) (s t : Fin k → K),
    (s ≠ t ∧ ∀ j, MvPolynomial.eval s (f j) = MvPolynomial.eval t (f j)) ↔
    ∃ u : Fin k → K, (∀ j, MvPolynomial.eval s (f j) - MvPolynomial.eval t (f j) = 0) ∧
      ∑ i, u i * (s i - t i) = 1 := by sorry
end OMA.S_mo_185646
