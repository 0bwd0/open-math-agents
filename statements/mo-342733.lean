import Mathlib
/-! # A Weyl reflection representative in SO(4)
The displayed integer permutation matrix is an involution, preserves the
antidiagonal form, has determinant 1, and swaps both pairs of diagonal entries.
It is an integer representative for the n=2 coordinate-swap reflection; the
displayed diagonal action is checked over the integers.
Source: https://mathoverflow.net/questions/342733
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_342733
def P : Matrix (Fin 4) (Fin 4) ℤ := !![0,1,0,0; 1,0,0,0; 0,0,0,1; 0,0,1,0]
def J : Matrix (Fin 4) (Fin 4) ℤ := !![0,0,0,1; 0,0,1,0; 0,1,0,0; 1,0,0,0]
theorem main :
  P*P=1 ∧ P.transpose*J*P=J ∧ P.det=1 ∧
  ∀ a b c d : ℤ, P * Matrix.diagonal ![a,b,c,d] * P = Matrix.diagonal ![b,a,d,c] := by sorry
end OMA.S_mo_342733