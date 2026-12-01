import OMAStatements.S_mo_406448
import Mathlib
open Complex MeasureTheory
 theorem OMA.solution : type_of% @OMA.S_mo_406448.main := by
  intro s z hs hs' hz hz' hi hj
  have si : 0 < s.im := by linarith
  have zi : 0 < z.im := by linarith
  have sn : s ≠ 0 := by intro h; simp [h] at hs
  have zn : z ≠ 0 := by intro h; simp [h] at hz
  have wn : s+z ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have vn : s+z+1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hb : ‖betaIntegral (s+1) (z+1)‖ ≤ 1 := by
    unfold betaIntegral
    simp only [add_sub_cancel_right]
    apply (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans
    have hc := betaIntegral_convergent (u := s+1) (v := z+1) (by simp; linarith) (by simp; linarith)
    simp only [add_sub_cancel_right] at hc
    calc _ ≤ ∫ x : ℝ in 0..1, (1:ℝ) := by
           apply intervalIntegral.integral_mono_on (by norm_num) hc.norm (intervalIntegrable_const)
           intro x hx
           rcases hx with ⟨hx,hy⟩
           rw [norm_mul, ← ofReal_one, ← ofReal_sub]
           have aux (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (w : ℂ) (hw : 0 < w.re) : ‖(a:ℂ)^w‖ ≤ 1 := by
             rcases ha.eq_or_lt with h|h
             · subst a; simp [zero_cpow (show w ≠ 0 by intro hh; simp [hh] at hw)]
             · rw [norm_cpow_eq_rpow_re_of_pos h]; exact Real.rpow_le_one ha ha' hw.le
           exact mul_le_one₀ (aux x hx hy s hs) (norm_nonneg _) (aux _ (by linarith) (by linarith) z hz)
         _ = 1 := by simp
  have he : Gamma s * Gamma z / Gamma (s+z) = betaIntegral (s+1) (z+1) * ((s+z)*(s+z+1)) / (s*z) := by
    rw [betaIntegral_eq_Gamma_mul_div _ _ (by simp; linarith) (by simp; linarith), show s+1+(z+1) = (s+z+1)+1 by ring, Gamma_add_one _ vn, Gamma_add_one _ wn, Gamma_add_one _ sn, Gamma_add_one _ zn]
    field_simp
    <;> ring
  have sb := Complex.norm_le_abs_re_add_abs_im s
  have zb := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hs,abs_of_pos si] at sb
  rw [abs_of_pos hz,abs_of_pos zi] at zb
  have hsum := norm_add_le s z
  have hone := norm_add_le (s+z) (1:ℂ)
  simp only [norm_one] at hone
  rw [he, norm_div, norm_mul, norm_mul, norm_mul]
  apply div_le_div₀ (by positivity) _ (by positivity) (mul_le_mul (le_trans (le_abs_self _) (abs_im_le_norm s)) (le_trans (le_abs_self _) (abs_im_le_norm z)) zi.le (norm_nonneg s))
  calc _ ≤ 1 * ((s.im+z.im+3)*(s.im+z.im+3)) := by gcongr <;> linarith
       _ = _ := by ring
