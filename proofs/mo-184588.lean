import OMAStatements.S_mo_184588
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184588.main := by
  intro E _ _ x ε hε
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  refine ⟨min (ε / 2) (1 / (‖x‖ + 1)), lt_min (by linarith) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_min (by linarith) (by positivity))]
  calc min (ε / 2) (1 / (‖x‖ + 1)) * ‖x‖ ≤ 1 / (‖x‖ + 1) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hx
    _ ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; linarith
