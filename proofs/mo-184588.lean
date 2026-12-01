import OMAStatements.S_mo_184588
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184588.main := by
  intro E _ _ x ε hε
  let t := min (ε / 2) (1 / (‖x‖ + 1))
  have hd : 0 < ‖x‖ + 1 := by positivity
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  refine ⟨t, ht, lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hb : t ≤ 1 / (‖x‖ + 1) := min_le_right _ _
  have hc := (le_div_iff₀ hd).mp hb
  linarith only [hc, ht]