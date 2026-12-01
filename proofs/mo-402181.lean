import OMAStatements.S_mo_402181
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402181.main := by
  intro y t w hw
  constructor
  · have h := (((hw.fun_pow 2).sub_const y).fun_pow 2)
    apply h.congr_deriv
    ring
  · have h := mul_nonneg (sq_nonneg (w t)) (sq_nonneg (w t ^ 2 - y))
    linarith only [h]