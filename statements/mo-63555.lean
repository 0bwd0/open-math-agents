import Mathlib

/-!
# Congruence change after a Cholesky downdate
For the matrix-update question, if U is the inverse of the original
factor L, V is the inverse of the new factor, and S = U D U.transpose, then
S⋆ = (V L) S (V L)ᵀ. The identity holds for arbitrary square matrices
with L U = I, without symmetry or positivity assumptions. It is an
algebraic reduction and does not assert an O(N²) algorithm.
Source: https://mathoverflow.net/questions/63555
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_63555

theorem main : ∀ (ι : Type*) [Fintype ι] [DecidableEq ι] (L U V D : Matrix ι ι ℝ),
    L*U=1 →
    V*D*V.transpose = (V*L)*(U*D*U.transpose)*(V*L).transpose := by sorry
end OMA.S_mo_63555