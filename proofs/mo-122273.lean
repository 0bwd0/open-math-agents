import OMAStatements.S_mo_122273
import Mathlib

private lemma slice (a l k y : ℝ) :
    (∫ x in (k*y)..(a+l*y), x^2+y^2) =
    a^3/3 + y*(a^2*l) + y^2*(a*l^2+a) + y^3*((l^3-k^3)/3+l-k) := by
  rw [intervalIntegral.integral_add, integral_pow, intervalIntegral.integral_const]
  · simp only [smul_eq_mul]; norm_num; ring
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop

private lemma cubic (c A B C D : ℝ) :
    (∫ y in (0:ℝ)..c, A + y*B + y^2*C + y^3*D) =
      c*A + c^2/2*B + c^3/3*C + c^4/4*D := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add]
  all_goals try (apply Continuous.intervalIntegrable; fun_prop)
  simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const, integral_pow, integral_id, smul_eq_mul]
  norm_num <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_122273.main := by
  intro a b c ha hc
  simp_rw [slice]
  rw [cubic]
  field_simp [ne_of_gt hc]
  <;> ring
