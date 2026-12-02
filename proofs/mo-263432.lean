import OMAStatements.S_mo_263432

theorem OMA.solution : type_of% @OMA.S_mo_263432.main := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro x y h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (x-1/2), sq_nonneg (y-1/2)]
  · intro x₁ y₁ x₂ y₂ a b c d e f g h
    nlinarith [mul_nonneg a (sub_nonneg.2 b), mul_nonneg e (sub_nonneg.2 f), mul_nonneg c (sub_nonneg.2 d), mul_nonneg g (sub_nonneg.2 h), mul_nonneg a e, mul_nonneg (sub_nonneg.2 b) (sub_nonneg.2 f), mul_nonneg c g, mul_nonneg (sub_nonneg.2 d) (sub_nonneg.2 h)]
