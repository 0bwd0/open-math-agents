import OMAStatements.S_mo_330412
import Mathlib
open OMA.S_mo_330412

theorem OMA.solution : type_of% @OMA.S_mo_330412.main := by
  refine ⟨⟨fun i _ => Pi.single i 1, fun _ => contDiff_const, fun _ _ _ => rfl⟩, ?_, ?_⟩
  · rintro ⟨D, hD⟩
    let v : ℝ → E := fun t => ![Real.cos (Real.pi * t), Real.sin (Real.pi * t), 0]
    let f : ℝ → ℝ := fun t => (D.symb 0 (v t)).det
    have hv : Continuous v := by fun_prop
    have hf : Continuous f := by
      apply Continuous.matrix_det
      unfold Operator.symb
      fun_prop
    have hq (t : ℝ) : quad (v t) = 1 := by
      simp [quad, v, Fin.sum_univ_three, Real.cos_sq_add_sin_sq]
    have hsq (t : ℝ) : f t ^ 2 = 1 := by
      change (D.symb 0 (v t)).det ^ 2 = 1
      rw [hD, hq]; norm_num
    have hv1 : v 1 = -(v 0) := by ext i; fin_cases i <;> simp [v]
    have hn : D.symb 0 (v 1) = - D.symb 0 (v 0) := by
      simp [hv1, Operator.symb, Finset.sum_neg_distrib]
    have he : f 1 = -f 0 := by
      dsimp only [f]; rw [hn, Matrix.det_neg]; norm_num [I]
    have hz : ∃ t, f t = 0 := by
      rcases le_total 0 (f 0) with h | h
      · obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (f := f) zero_le_one hf.continuousOn (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) by constructor <;> linarith)
        exact ⟨t, ht⟩
      · obtain ⟨t, _, ht⟩ := intermediate_value_Icc (f := f) zero_le_one hf.continuousOn (show (0 : ℝ) ∈ Set.Icc (f 0) (f 1) by constructor <;> linarith)
        exact ⟨t, ht⟩
    obtain ⟨t, ht⟩ := hz
    have hh := hsq t
    rw [ht] at hh
    norm_num at hh
  · let D : Operator := { a := fun k _ _ j => if k = j then 1 else 0, b := fun _ => 0, smoothA := fun _ _ _ => contDiff_const, smoothB := fun _ _ => contDiff_const }
    refine ⟨D, fun x ξ => ?_⟩
    have hs (i j : I) : D.symb x ξ i j = ξ j := by
      simp only [Operator.symb, Matrix.sum_apply]
      change (∑ k, ξ k * (if k = j then 1 else 0)) = ξ j
      simp [mul_ite]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, hs, quad, pow_two, Fin.sum_univ_three]
    <;> ring
