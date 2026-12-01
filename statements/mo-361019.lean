import Mathlib

/-! # Question about polynomials in ℂ[x,y,z]
https://mathoverflow.net/questions/361019

Regard the polynomials as bivariate in y,z over a coefficient ring R.
Taking R = ℂ[x] or R = F gives the two settings of the question.
-/
namespace OMA.S_mo_361019
open MvPolynomial

noncomputable section

/-- Two successive triangular shears, with a scaling on the z term. -/
def first {R : Type*} [CommRing R] (b : R) : MvPolynomial (Fin 2) R :=
  X 0 + C b * X 1 ^ 2

def second {R : Type*} [CommRing R] (a b c : R) : MvPolynomial (Fin 2) R :=
  C a * X 1 + C c * first b ^ 2

theorem main : ∀ (R : Type*) [CommRing R] (a b c : R),
    pderiv 0 (first b) * pderiv 1 (second a b c) -
    pderiv 1 (first b) * pderiv 0 (second a b c) = C a := by sorry

end
end OMA.S_mo_361019
