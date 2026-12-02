import OMAStatements.S_mo_228056

theorem OMA.solution : type_of% @OMA.S_mo_228056.main := by
  intro I a b c
  constructor
  · rintro ⟨x, hx | hx, h⟩ <;> subst hx
    · left; intro i; simpa using h i
    · right; intro i; simpa using h i
  · rintro (h | h)
    · exact ⟨0, Or.inl rfl, fun i => by simp [h i]⟩
    · exact ⟨1, Or.inr rfl, fun i => by simpa using h i⟩
