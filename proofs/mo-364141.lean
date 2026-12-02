import OMAStatements.S_mo_364141

theorem OMA.solution : type_of% @OMA.S_mo_364141.main := by
  intro C h
  have h1 : ∀ ρ : ℝ, (∫ r : ℝ in 0..ρ, r) = ρ ^ 2 / 2 := by
    intro ρ; simp [integral_id]
  simp only [h1] at h
  have h2 : ∀ ρ : ℝ, (ρ ^ 2 / 2) ^ 2 / ρ = ρ ^ 3 / 4 := by
    intro ρ; by_cases hρ : ρ = 0
    · simp [hρ]
    · field_simp; ring
  simp only [h2] at h
  have h3 : (∫ ρ : ℝ in 0..1, ρ ^ 3 / 4) = 1 / 16 := by
    simp [intervalIntegral.integral_div, integral_pow]; norm_num
  rw [h3] at h
  norm_num at h
  linarith
