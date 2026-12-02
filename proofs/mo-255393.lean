import OMAStatements.S_mo_255393

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_255393.main := by
  intro Y L
  have hnorm : ∀ t : ℝ, 0 < t → ‖OMA.S_mo_255393.integrand Y L t‖ = t ^ (-2 : ℝ) := by
    intro t ht
    unfold OMA.S_mo_255393.integrand
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, norm_one,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
      Real.rpow_neg ht.le, one_div]
    norm_num
  refine ⟨hnorm, fun hint => ?_⟩
  have h2 : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioo 0 1) :=
    IntegrableOn.congr_fun (f := fun t => ‖OMA.S_mo_255393.integrand Y L t‖) hint.norm
      (fun t ht => hnorm t ht.1) measurableSet_Ioo
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)] at h2
  norm_num at h2
