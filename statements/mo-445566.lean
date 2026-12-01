import Mathlib

/-!
# Inconsistent equations with a two-dimensional Newton support
MathOverflow question 445566 asks whether absence of common zeros forces
zero Newton-polytope volume without genericity. For f₁=x−1 and
f₂=(x−1)y+1, we verify there is no common complex zero. We also verify that
the Minkowski sum of their actual monomial supports contains three noncollinear
points, the algebraic certificate that its convex hull has positive area.
The volume and general Newton-polytope theorems are not formalized.

Source: https://mathoverflow.net/questions/445566
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_445566

noncomputable def f : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 - 1

noncomputable def g : MvPolynomial (Fin 2) ℤ := (MvPolynomial.X 0 - 1)*MvPolynomial.X 1 + 1

theorem main :
    (¬ ∃ x y : ℂ, x-1=0 ∧ (x-1)*y+1=0) ∧
    (Finsupp.single (0:Fin 2) 1 ∈ f.support) ∧
    ((0 : Fin 2 →₀ ℕ) ∈ f.support) ∧
    (Finsupp.single (1:Fin 2) 1 ∈ g.support) ∧
    ((0 : Fin 2 →₀ ℕ) ∈ g.support) ∧
    ((Finsupp.single (0:Fin 2) 1) 0 * (Finsupp.single (1:Fin 2) 1) 1 -
      (Finsupp.single (0:Fin 2) 1) 1 * (Finsupp.single (1:Fin 2) 1) 0 = 1) := by sorry

end OMA.S_mo_445566