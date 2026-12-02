import OMAStatements.S_mo_476334
import Mathlib

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_476334.main := by
  intro n hn
  have h := moebius_mul_coe_zeta
  have := congrArg (fun f : ArithmeticFunction ℤ => f n) h
  simp only [coe_mul_zeta_apply, one_apply_ne (by omega : n ≠ 1)] at this
  exact_mod_cast this
