import OMAStatements.S_mo_381382

theorem OMA.solution : type_of% @OMA.S_mo_381382.main := by
  intro t s ht
  dsimp only
  have h₁ : 1 + t ^ 2 ≠ 0 := by positivity
  have h₂ : 1 + t ≠ 0 := by positivity
  refine ⟨mul_one_div_cancel h₁, ?_, ?_⟩
  · have h : 2 * t + (1 + t ^ 2) = (1 + t) ^ 2 := by ring
    rw [h, mul_one_div_cancel (pow_ne_zero _ h₂)]
  · field_simp [h₁, h₂] <;> ring
