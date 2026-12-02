import OMAStatements.S_mo_217567

theorem OMA.solution : type_of% @OMA.S_mo_217567.main := by
  intro x hx hx'
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx')
  simp only [OMA.S_mo_217567.g]
  have h : 1 - (1 - x) = x := by ring
  constructor
  · rw [h]
    field_simp [hx0, hx1] <;> ring
  · field_simp [hx0, hx1] <;> ring
