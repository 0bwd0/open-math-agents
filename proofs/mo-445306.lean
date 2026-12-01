import OMAStatements.S_mo_445306
import Mathlib
open Filter Topology MeasureTheory
private noncomputable def F (n : ℕ) (x : ℝ) := x^(n+2) / ((n:ℝ)+2)
private theorem dF (n : ℕ) : deriv (F n) = fun x : ℝ => x^(n+1) := by
  funext x
  unfold F
  rw [((hasDerivAt_pow (n+2) x).div_const ((n:ℝ)+2)).deriv]
  push_cast
  field_simp
private theorem ip (n : ℕ) : (∫ x in (0:ℝ)..1, x^n) = 1 / ((n:ℝ)+1) := by simp [integral_pow]
private theorem limsq (k : ℕ) : Tendsto (fun n : ℕ => ∫ x in (0:ℝ)..1, (x^(n+k))^2) atTop (𝓝 0) := by
  simp only [← pow_mul, ip, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, one_div]
  apply tendsto_inv_atTop_zero.comp
  exact tendsto_atTop_add_const_right _ 1 (Tendsto.atTop_mul_const (by norm_num : (0:ℝ)<2) (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
theorem OMA.solution : type_of% @OMA.S_mo_445306.main := by
  refine ⟨fun _ => 0, fun _ => 1, F, contDiff_const, contDiff_const, ?_, ?_, ?_, ?_⟩
  · intro n; unfold F; fun_prop
  · simp only [sub_zero, F, div_pow, intervalIntegral.integral_div]
    have H : Tendsto (fun n : ℕ => ((n:ℝ)+2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa only [div_eq_mul_inv, inv_pow, zero_pow (by decide : 2 ≠ 0), mul_zero] using (limsq 2).mul (H.pow 2)
  · simpa [dF] using limsq 1
  · simp only [one_mul, dF, deriv_const', intervalIntegral.integral_zero]
    have E (n : ℕ) : (∫ x in (0:ℝ)..1, deriv (fun y : ℝ => y^(n+1)) x) = 1 := by
      rw [intervalIntegral.integral_deriv_eq_sub]
      · simp
      · intro x hx; fun_prop
      · apply Continuous.intervalIntegrable
        exact (show ContDiff ℝ 1 (fun x : ℝ => x^(n+1)) by fun_prop).continuous_deriv le_rfl
    simp only [E]
    intro H
    have := tendsto_nhds_unique tendsto_const_nhds H
    norm_num at this
