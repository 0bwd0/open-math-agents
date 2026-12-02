import OMAStatements.S_mo_279695

theorem OMA.solution : type_of% @OMA.S_mo_279695.main := by
  intro x y P Q h₁ h₂
  dsimp only
  field_simp
  <;> ring
