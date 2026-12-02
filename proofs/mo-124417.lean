import OMAStatements.S_mo_124417

theorem OMA.solution : type_of% @OMA.S_mo_124417.main := by
  refine ⟨AddSubgroup.zmultiples 1, AddSubgroup.mem_zmultiples 1, ?_⟩
  intro h
  rw [AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨k, hk⟩ := h
  simp at hk
  have h2 : ((2 * k : ℤ) : ℚ) = 1 := by push_cast; rw [hk]; norm_num
  have h3 : 2 * k = 1 := by exact_mod_cast h2
  omega
