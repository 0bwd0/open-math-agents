import OMAStatements.S_mo_427691

namespace OMA.X_mo_427691
open Matrix OMA.S_mo_427691

noncomputable def a : Fin 2 → ℝ := ![3, 1]
noncomputable def b : Fin 2 → ℝ := ![1, 1]
noncomputable def Xm : M := diagonal (fun i => (a i : ℂ))
noncomputable def Ym : M := diagonal ![1, -1]

theorem normSq_two (v : Fin 2 → ℂ) : normSq v = Complex.normSq (v 0) + Complex.normSq (v 1) := by
  simp [normSq, Fin.sum_univ_two]

end OMA.X_mo_427691

open Matrix OMA.S_mo_427691 OMA.X_mo_427691 in
theorem OMA.solution : type_of% @OMA.S_mo_427691.main := by
  refine ⟨Xm, Ym, a, b, 2, by norm_num [a], by norm_num [a], by norm_num [b], by norm_num [b],
    ⟨1, 1, ?_⟩, ⟨diagonal ![1, -1], 1, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, by simp [Xm]⟩
  · refine ⟨⟨?_, ?_⟩, ⟨by simp, by simp⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [diagonal_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [diagonal_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Ym, b, diagonal_apply]
  · refine ⟨by norm_num, fun v => ?_, ![1, 0], ?_, ?_⟩
    · have : (Xm - Ym) *ᵥ v = ![2 * v 0, 2 * v 1] := by
        ext i; fin_cases i <;> simp [Xm, Ym, a, mulVec, dotProduct, Fin.sum_univ_two, diagonal_apply] <;> norm_num
      rw [this, normSq_two, normSq_two]; simp [Complex.normSq_mul]; nlinarith [Complex.normSq_nonneg (v 0)]
    · simp [normSq_two]
    · have : (Xm - Ym) *ᵥ ![1, 0] = ![2, 0] := by
        ext i; fin_cases i <;> simp [Xm, Ym, a, mulVec, dotProduct, Fin.sum_univ_two, diagonal_apply] <;> norm_num
      rw [this, normSq_two]; simp; norm_num
  · refine ⟨by norm_num, fun v => ?_, ![1, 0], ?_, ?_⟩
    · have : diagonal (fun i => ((a i - b i : ℝ) : ℂ)) *ᵥ v = ![2 * v 0, 0] := by
        ext i; fin_cases i <;> simp [a, b, mulVec, dotProduct, Fin.sum_univ_two, diagonal_apply] <;> norm_num
      rw [this, normSq_two, normSq_two]; simp [Complex.normSq_mul]; nlinarith [Complex.normSq_nonneg (v 1)]
    · simp [normSq_two]
    · have : diagonal (fun i => ((a i - b i : ℝ) : ℂ)) *ᵥ ![1, 0] = ![2, 0] := by
        ext i; fin_cases i <;> simp [a, b, mulVec, dotProduct, Fin.sum_univ_two, diagonal_apply] <;> norm_num
      rw [this, normSq_two]; simp; norm_num
  · rintro ⟨U, V, ⟨hU, hV, hX⟩, ⟨-, -, hY⟩⟩
    have hE : diagonal (fun i => ((b i : ℝ) : ℂ)) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [b, diagonal_apply]
    rw [hE, Matrix.mul_one] at hY
    have key : Xm * Ymᴴ = U * diagonal (fun i => (a i : ℂ)) * Uᴴ := by
      rw [hX, hY, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᴴ V, hV.1, Matrix.one_mul]
    have e := congrFun (congrFun key 1) 1
    have lhs : (Xm * Ymᴴ) 1 1 = -1 := by
      simp [Xm, Ym, a, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]
    rw [lhs] at e
    simp [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, a] at e
    have e2 := congrArg Complex.re e
    simp [Complex.mul_re, Complex.mul_im] at e2
    nlinarith [sq_nonneg (U 1 0).re, sq_nonneg (U 1 0).im, sq_nonneg (U 1 1).re, sq_nonneg (U 1 1).im]
