import OMAStatements.S_mo_220490
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220490.main := by
  intro n P Q hP hQ
  have h : (P + Q) * (P + Q) = P + Q + (P * Q + Q * P) := by
    rw [add_mul, mul_add, mul_add, hP, hQ]
    abel
  rw [h]
  constructor
  · intro h2
    have := congrArg (fun M => M - (P + Q)) h2
    simpa using this
  · intro h2
    rw [h2, add_zero]
