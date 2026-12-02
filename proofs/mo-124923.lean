import OMAStatements.S_mo_124923

theorem OMA.solution : type_of% @OMA.S_mo_124923.main := by
  intro x hx
  have h0 : (0:ℝ) ^ 0 = 1 := by norm_num
  have e0x : OMA.S_mo_124923.e0 x = (1 - x)⁻¹ := by
    unfold OMA.S_mo_124923.e0
    exact tsum_geometric_of_abs_lt_one hx
  have e00 : OMA.S_mo_124923.e0 0 = 1 := by
    unfold OMA.S_mo_124923.e0
    simp [zero_pow_eq]
  have : (fun i : ℕ => OMA.S_mo_124923.e0 (x * (0:ℝ) ^ i)) = fun i => if i = 0 then (1 - x)⁻¹ else 1 := by
    funext i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [pow_zero, mul_one, if_true, e0x]
    · simp [zero_pow hi.ne', hi.ne', e00]
  rw [this]
  convert (hasProd_single (f := fun i : ℕ => if i = 0 then (1 - x)⁻¹ else (1:ℝ)) 0 (by intro b hb; simp [hb])) using 1
  simp
