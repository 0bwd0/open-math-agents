import Mathlib

/-!
# The symmetric matrix in the question

The explicit complex matrix A = [[2i,1],[1,0]] from the question is
symmetric, while A-iI is a nonzero square-zero matrix. In particular this
is a nontrivial Jordan block at i, explaining the non-diagonalizability
used in the question's obstruction to orthogonal Schur decomposition.

Source: https://mathoverflow.net/questions/377575
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_377575

def A : Matrix (Fin 2) (Fin 2) ℂ := !![2*Complex.I, 1; 1, 0]

theorem main : A.transpose = A ∧
    (A - Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2 = 0 ∧
    A - Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by sorry

end OMA.S_mo_377575