import OMAStatements.S_mo_436687
import Mathlib
open MvPolynomial
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436687.main) := by
  intro h
  let C : Matrix (Fin 3) (Fin 1) (MvPolynomial (Fin 1) ℚ) := fun i _ => if i = 0 then 1 else X 0 ^ 2
  have hc : ∀ i x, degreeOf x (C i 0) < 3 := by
    intro i x
    apply lt_of_le_of_lt (degreeOf_le_totalDegree _ _)
    by_cases hi : i = 0 <;> simp [C, hi, totalDegree_X_pow]
  obtain ⟨m, hm, A, B, he, hd⟩ := h ℚ 1 3 (by decide) (by decide) C hc
  interval_cases m
  · have e := congrFun (congrFun he 0) 0
    simpa [Matrix.mul_apply, C] using e
  · have e : A 0 0 * B 0 0 = 1 := by simpa [Matrix.mul_apply, C] using congrFun (congrFun he 0) 0
    have e' : A 1 0 * B 0 0 = X 0 ^ 2 := by simpa [Matrix.mul_apply, C] using congrFun (congrFun he 1) 0
    have hn : A 0 0 * B 0 0 ≠ 0 := by rw [e]; exact one_ne_zero
    have d := totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
    rw [e, totalDegree_one] at d
    have t := totalDegree_mul (A 1 0) (B 0 0)
    rw [e', totalDegree_X_pow] at t
    have := hd 1 0
    omega
