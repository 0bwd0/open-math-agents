import OMAStatements.S_mo_145852

theorem OMA.solution : type_of% @OMA.S_mo_145852.main := by
  intro n x h
  refine ⟨fun i => by simp [one_div], ?_⟩
  exact ⟨fun hh i => by
    have hi := (le_div_iff₀ (h i)).1 (sub_nonneg.mp (hh i))
    simpa using hi,
    fun hh i => sub_nonneg.mpr ((le_div_iff₀ (h i)).2 (by simpa using hh i))⟩
