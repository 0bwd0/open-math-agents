import OMAStatements.S_mo_302718
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_302718.main := by
  intro R _ n A X
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc]
