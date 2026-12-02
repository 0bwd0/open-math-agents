import OMAStatements.S_mo_106892

theorem OMA.solution : type_of% @OMA.S_mo_106892.main := by
  intro a b c d hab hcd
  constructor
  · intro h; refine ⟨by linarith, by linarith, h, by linarith⟩
  · intro h; exact h.2.2.1
