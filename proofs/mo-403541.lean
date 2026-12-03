import OMAStatements.S_mo_403541

theorem OMA.solution : type_of% @OMA.S_mo_403541.main := by
  constructor
  · rfl
  constructor
  · intro u v hu hv
    rw [OMA.S_mo_403541.evenWord] at hu hv ⊢
    rw [List.length_append]
    omega
  · exact ⟨[()], [(), ()], [()], by simp, by simp [OMA.S_mo_403541.evenWord], by simp [OMA.S_mo_403541.evenWord], by simp [OMA.S_mo_403541.evenWord]⟩
