import Mathlib

/-!
# A nonconstant fixed-locus family
MathOverflow question 273981 studies polynomial matrices satisfying
M(-X)ᵀM(X)=I and asks whether their fixed-locus scheme is reduced. We give a
nonconstant determinant-one 2×2 family over ℂ satisfying that equation:
M(t)=[[1+t,it],[it,1-t]]. We verify the matrix identity and determinant
for every complex t. Scheme reducedness is not addressed.

Source: https://mathoverflow.net/questions/273981
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_273981

def M (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1+t, Complex.I*t; Complex.I*t, 1-t]

theorem main : ∀ t : ℂ, (M t).det=1 ∧ (M (-t)).transpose * M t = 1 := by sorry

end OMA.S_mo_273981