import OMAStatements.S_mo_353730

open OMA.S_mo_353730 MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_353730.main := by
  dsimp only
  refine ⟨inferInstance, by simp, by simp, ?_, by simp, ?_, ?_⟩
  · intro ω
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Eigenvalues, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.diagonal_apply, pow_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Swap, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]
  · have h : Swap ≠ (1 : Mat) := by
      intro he
      have := congrArg (fun A : Mat => A 0 0) he
      norm_num [Swap, Matrix.one_apply] at this
    simp [h]
