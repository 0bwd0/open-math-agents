import OMAStatements.S_mo_361019
import Mathlib

open MvPolynomial OMA.S_mo_361019

theorem OMA.solution : type_of% @OMA.S_mo_361019.main := by
  intro R _ a b c
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp [first, second, pow_two, pderiv_mul, pderiv_X_self, pderiv_X_of_ne h01,
    pderiv_X_of_ne h01.symm] <;> ring
