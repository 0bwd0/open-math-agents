import OMAStatements.S_mo_380192

theorem OMA.solution : type_of% @OMA.S_mo_380192.main := by
  intro a k j hj
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hj
  refine ⟨(m : ℤ) * a ^ j, ?_⟩
  have h : (j.factorial : ℚ) ≠ 0 := by positivity
  have : (k.factorial : ℚ) = j.factorial * m := by exact_mod_cast hm
  rw [this]; push_cast; field_simp
