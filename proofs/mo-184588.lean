import OMAStatements.S_mo_184588

theorem OMA.solution : type_of% @OMA.S_mo_184588.main := by
  intro E _ _ x ε hε
  let t : ℝ := min (ε / 2) (1 / (‖x‖ + 1))
  have hx1 : 0 < ‖x‖ + 1 := by positivity
  have ht_pos : 0 < t := lt_min (half_pos hε) (div_pos one_pos hx1)
  refine ⟨t, ht_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε), ?_⟩
  rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
  calc
    t * ‖x‖ ≤ (1 / (‖x‖ + 1)) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg x)
    _ ≤ (1 / (‖x‖ + 1)) * (‖x‖ + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = 1 := one_div_mul_cancel hx1.ne'
