import Mathlib

/-! # Extension of morphism to its projective closure
https://mathoverflow.net/questions/401206

Test the proposed extension property on the standard affine plane in its
projective closure, the projective plane, with target the projective line.
Use the classical local homogeneous-coordinate description of regular maps:
on basic open neighbourhoods they are given by pairs of forms of equal
degree with no simultaneous zero there.
-/
namespace OMA.S_mo_401206

abbrev P (n : ℕ) := Projectivization ℂ (Fin (n+1) → ℂ)
abbrev Form (n : ℕ) := MvPolynomial (Fin n) ℂ

noncomputable def aff (x y : ℂ) : P 2 :=
  Projectivization.mk ℂ ![x,y,1] (by intro h; simpa using congrFun h 2)

noncomputable def pair (a b : ℂ) (h : a ≠ 0 ∨ b ≠ 0) : P 1 :=
  Projectivization.mk ℂ ![a,b] (by
    intro e
    rcases h with h | h
    · exact h (congrFun e 0)
    · exact h (congrFun e 1))

 def Regular (F : P 2 → P 1) : Prop :=
  ∀ (v : Fin 3 → ℂ) (_ : v ≠ 0), ∃ (D A B : Form 3) (e d : ℕ),
    D.IsHomogeneous e ∧ A.IsHomogeneous d ∧ B.IsHomogeneous d ∧
    MvPolynomial.eval v D ≠ 0 ∧ ∀ (w : Fin 3 → ℂ) (hw : w ≠ 0),
    MvPolynomial.eval w D ≠ 0 → ∃ h,
      F (Projectivization.mk ℂ w hw) = pair (MvPolynomial.eval w A) (MvPolynomial.eval w B) h

theorem main : ∀ (p q : Form 2)
    (h : ∀ x y : ℂ, MvPolynomial.eval ![x,y] p ≠ 0 ∨ MvPolynomial.eval ![x,y] q ≠ 0),
    ∃ F : P 2 → P 1, Regular F ∧ ∀ x y : ℂ,
      F (aff x y) = pair (MvPolynomial.eval ![x,y] p) (MvPolynomial.eval ![x,y] q) (h x y) := by sorry

end OMA.S_mo_401206
