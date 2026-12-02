import OMAStatements.S_mo_69588

theorem OMA.solution : type_of% @OMA.S_mo_69588.main := by
  intro J x hJ
  constructor
  · intro h
    by_contra hx
    rcases lt_or_gt_of_ne hx with hx | hx
    · have : Real.arctan x < 0 := by
        have := Real.arctan_strictMono hx; simpa using this
      nlinarith
    · have : 0 < Real.arctan x := by
        have := Real.arctan_strictMono hx; simpa using this
      nlinarith
  · intro h; subst h; simp
