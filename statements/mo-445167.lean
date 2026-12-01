import Mathlib

/-!
# The one-dimensional column-generation problem

For d=1, a subspace of ℤ is an ideal I and the determinant of the
1-by-1 matrix with column v is v. Such a column has determinant ±1
exactly when I is the whole of ℤ. This gives the complete d=1 criterion
for the question; it makes no complexity claim for higher dimensions.

Source: https://mathoverflow.net/questions/445167
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_445167

theorem main : ∀ I : Ideal ℤ,
    (∃ v ∈ I, Matrix.det (!![v] : Matrix (Fin 1) (Fin 1) ℤ) = 1 ∨
      Matrix.det (!![v] : Matrix (Fin 1) (Fin 1) ℤ) = -1) ↔ I = ⊤ := by sorry

end OMA.S_mo_445167