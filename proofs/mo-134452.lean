import OMAStatements.S_mo_134452

theorem OMA.solution : type_of% @OMA.S_mo_134452.main := by
  intro n A B e he
  have h := congrArg Matrix.det he
  rw [Matrix.det_diagonal] at h
  rw [← h]
  simp only [Units.val_mul, Matrix.det_mul]
  have ha : Matrix.det (A : Matrix (Fin n) (Fin n) ℂ) * Matrix.det ((A⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [← Matrix.det_mul]; simp
  have hb : Matrix.det (B : Matrix (Fin n) (Fin n) ℂ) * Matrix.det ((B⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [← Matrix.det_mul]; simp
  linear_combination (Matrix.det (B : Matrix (Fin n) (Fin n) ℂ) * Matrix.det ((B⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) * ha + hb
