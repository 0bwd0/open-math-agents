import OMAStatements.S_mo_476334
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476334.main := by
  intro n hn
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, ArithmeticFunction.coe_zeta_apply,
    ArithmeticFunction.natCoe_apply, mul_one] at h
  have hne : n ≠ 1 := Nat.ne_of_gt hn
  rw [if_neg hne] at h
  have h0 : n ≠ 0 := by omega
  rw [Nat.sum_divisorsAntidiagonal' (f := fun d _ => ArithmeticFunction.moebius d)] at h
  exact h
