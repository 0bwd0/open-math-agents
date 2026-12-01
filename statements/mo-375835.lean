import Mathlib

/-!
Source: https://mathoverflow.net/questions/375835
Formalization: AI-generated with Codex, submitted by @Genbox.

For p = 2, two explicit commuting involutions in GL₄(F₂) generate four distinct matrices. This supplies an elementary abelian subgroup of order four; the theorem checks the matrix identities and distinctness, not the classification or count of conjugacy classes.
-/
namespace OMA.S_mo_375835

theorem main :
    let A : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![1,1,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,1]
    let B : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![1,0,1,0; 0,1,0,0; 0,0,1,0; 0,0,0,1]
    A * A = 1 ∧ B * B = 1 ∧ A * B = B * A ∧
    A ≠ 1 ∧ B ≠ 1 ∧ A ≠ B ∧ A * B ≠ 1 ∧ A * B ≠ A ∧ A * B ≠ B := by sorry

end OMA.S_mo_375835