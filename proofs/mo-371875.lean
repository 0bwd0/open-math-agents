import OMAStatements.S_mo_371875

theorem OMA.solution : type_of% @OMA.S_mo_371875.main := by
  intro X a b c hab hac
  rw [← Function.comp_assoc, ← hab, Function.comp_assoc, hac, ← Function.comp_assoc]
