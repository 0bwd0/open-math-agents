import OMAStatements.S_mo_328600

theorem OMA.solution : type_of% @OMA.S_mo_328600.main := by
  intro x y z
  refine ⟨by simp [Matrix.det_fin_two]; ring, fun hx => by simp [Matrix.det_fin_two]; exact hx, ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr ⟨(mul_eq_zero.mp h1).resolve_left hx, (mul_eq_zero.mp h2).resolve_left hx⟩
  · rintro (h | ⟨h1, h2⟩)
    · simp [h]
    · simp [h1, h2]
