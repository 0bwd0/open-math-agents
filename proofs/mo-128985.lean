import OMAStatements.S_mo_128985

theorem OMA.solution : type_of% @OMA.S_mo_128985.main := by
  intro X _ c hc
  refine ⟨fun x y => add_pos_of_nonneg_of_pos dist_nonneg hc,
    fun x y => by rw [dist_comm x y], fun x y z => ?_, fun x => by simp⟩
  linarith [dist_triangle x y z]
