import OMAStatements.S_mo_220040

theorem OMA.solution : type_of% @OMA.S_mo_220040.main := by
  intro f hf
  have h1 := LinearMap.finrank_range_le f
  have h2 : Module.finrank ℝ (LinearMap.range f) = 15 := by
    rw [LinearMap.range_eq_top.mpr hf]; simp
  simp at h1 h2
  omega
