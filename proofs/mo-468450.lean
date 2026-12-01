import OMAStatements.S_mo_468450

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_468450.main := by
  intro C _ X Y g h
  refine ⟨g X (𝟙 X), ?_, ?_⟩
  · intro Z f
    simpa using h f (𝟙 X)
  · intro f hf
    simpa using (hf X (𝟙 X)).symm
