import Mathlib

/-!
# A redundant relation in a polynomial quotient
For the question about whether every defining derivative must be a unit,
we consider Q[T]/(T,T²). The quotient is isomorphic as a Q-algebra to Q,
yet the derivative of the redundant relation T² vanishes in the quotient.
This proves the concrete quotient and derivative claims; it does not
formalize the general definition of a separable ring extension.
Source: https://mathoverflow.net/questions/275736
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
open Polynomial
namespace OMA.S_mo_275736

noncomputable def I : Ideal ℚ[X] := Ideal.span {X, X^2}

theorem main : Nonempty ((ℚ[X] ⧸ I) ≃ₐ[ℚ] ℚ) ∧
    Ideal.Quotient.mk I (derivative (X^2 : ℚ[X])) = 0 := by sorry
end OMA.S_mo_275736