import OMAStatements.S_mo_259813

open Matrix Unitary

theorem OMA.solution : type_of% @OMA.S_mo_259813.main := by
  intro n _ _ _ A B hA hB
  dsimp only
  let U := hB.isHermitian.eigenvectorUnitary
  let U₀ : Matrix n n ℝ := U
  let U₁ : Matrix n n ℝ := (star U : unitary (Matrix n n ℝ))
  let C := conjStarAlgAut ℝ _ (star U) A
  let d := hB.isHermitian.eigenvalues
  change (∀ i, 0 < C i i / A.trace) ∧ (∑ i, C i i / A.trace) = 1 ∧
      (A * B).trace / A.trace = ∑ i, (C i i / A.trace) * d i ∧ _
  have hU : U₁ * U₀ = 1 := coe_star_mul_self U
  have hU' : U₀ * U₁ = 1 := coe_mul_star_self U
  have hC : C = U₁ * A * U₀ := conjStarAlgAut_star_apply U A
  have hU₁ : U₁ = U₀ᴴ := rfl
  have hInj : Function.Injective U₀.mulVec := by
    intro x y h
    have he := congrArg U₁.mulVec h
    simpa only [mulVec_mulVec, hU, one_mulVec] using he
  have hCpos : C.PosDef := by rw [hC,hU₁]; exact hA.conjTranspose_mul_mul_same hInj
  have hCtr : C.trace = A.trace := by rw [hC, trace_mul_cycle, hU', one_mul]
  have hBdiag : B = U₀ * diagonal d * U₁ := by
    change B = (U : Matrix n n ℝ) * diagonal d * star (U : Matrix n n ℝ)
    simpa only [U, d, conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq] using hB.isHermitian.spectral_theorem
  have hAB : (A * B).trace = ∑ i, C i i * d i := by
    rw [hBdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_cycle,
      ← Matrix.mul_assoc, ← hC]
    simp only [trace, diag, mul_diagonal]
  have hw (i : n) : 0 < C i i / A.trace := div_pos hCpos.diag_pos hA.trace_pos
  have hs : ∑ i, C i i / A.trace = 1 := by
    rw [← Finset.sum_div]
    change C.trace / A.trace = 1
    rw [hCtr, div_self hA.trace_pos.ne']
  have hh : (A * B).trace / A.trace = ∑ i, (C i i / A.trace) * d i := by
    rw [hAB, Finset.sum_div]
    congr 1
    ext i
    ring
  refine ⟨hw,hs,hh,?_⟩
  let b := (A * B).trace / A.trace
  have hb : 0 < b := by
    rw [show b = _ from hh]
    exact Finset.sum_pos (fun i _ => mul_pos (hw i) (hB.eigenvalues_pos i)) Finset.univ_nonempty
  refine ⟨b • (1 : Matrix n n ℝ), ?_, ?_, ?_⟩
  · rw [Matrix.smul_one_eq_diagonal]
    apply Matrix.PosDef.diagonal
    intro i
    exact hb
  · simp [Matrix.mul_smul, Matrix.smul_mul]
  · simp only [Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul, b]
    field_simp [hA.trace_pos.ne']
