import Mathlib
/-! # Polynomial maps into the special orthogonal circle
For any number of variables, complex polynomials P,Q satisfying P²+Q²=1
have P constant. Thus the first coordinate of a polynomial map into SO(2)
is constant, obstructing the surjective affine-space parametrization proposed
in the question, already for SO(2) over the complex numbers.
Source: https://mathoverflow.net/questions/403787
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_403787
theorem main : ∀ (m : ℕ) (P Q : MvPolynomial (Fin m) ℂ),
  P^2 + Q^2 = 1 → ∃ c : ℂ, P = MvPolynomial.C c := by sorry
end OMA.S_mo_403787