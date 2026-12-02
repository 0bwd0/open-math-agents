import OMAStatements.S_mse_4265002

theorem OMA.solution : type_of% @OMA.S_mse_4265002.main := by
  intro n q s t i k hi h₁ h₂ h₃
  constructor
  · rw [pow_succ] at h₃
    linear_combination i * h₃ + q * h₂ - (q - 1) * h₁
  · apply (eq_div_iff (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hi)).mpr
    linear_combination -i * h₁ - 2 * h₂
