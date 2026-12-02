import OMAStatements.S_mo_216152
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_216152.main := by
  intro a c ha
  set b : ℝ := Real.exp (-(c * Real.log a)) with hb
  have hb0 : 0 < b := Real.exp_pos _
  have hint : IntegrableOn (fun x : ℝ => b * Real.exp (-(b * x))) (Ioi 0) := by
    have := (exp_neg_integrableOn_Ioi 0 hb0).const_mul b
    simp only [neg_mul] at this
    exact this
  refine ⟨fun x => b * Real.exp (-(b * x)), ⟨by fun_prop, fun x _ => by positivity, hint, ?_⟩, ?_⟩
  · rw [integral_const_mul]
    have := integral_comp_mul_left_Ioi (fun x : ℝ => Real.exp (-x)) 0 hb0
    simp only [mul_zero] at this
    rw [this, integral_exp_neg_Ioi_zero, smul_eq_mul]
    field_simp
  · intro s hs
    let g : ℝ → ℂ := fun u => ((Real.exp (-u) : ℝ) : ℂ)
    have hF : (fun x : ℝ => (((b * Real.exp (-(b * x)) : ℝ)) : ℂ)) = fun x => (b : ℂ) • g (b * x) := by
      funext x; simp [g]
    have hg : MellinConvergent g s := by
      have := Complex.GammaIntegral_convergent hs
      unfold MellinConvergent
      refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
      simp [g, mul_comm]
    rw [hF]
    refine ⟨?_, ?_⟩
    · exact MellinConvergent.const_smul ((MellinConvergent.comp_mul_left hb0).2 hg) _
    · rw [mellin_const_smul, mellin_comp_mul_left _ _ hb0]
      have h2 : mellin g s = Complex.Gamma s := by
        rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral_eq_mellin]
      rw [h2, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      congr 1
      have hbC : (b : ℂ) = Complex.exp (-(c * Real.log a) : ℝ) := by rw [hb, Complex.ofReal_exp]
      have hlogb : Complex.log (b : ℂ) = ((-(c * Real.log a) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_log hb0.le, hb, Real.log_exp]
      have hloga : Complex.log (a : ℂ) = ((Real.log a : ℝ) : ℂ) := by
        rw [← Complex.ofReal_log ha.le]
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hb0.ne'),
        Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'), hlogb, hloga]
      nth_rewrite 1 [hbC]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
