import OMAStatements.S_mo_506155
import Mathlib
open OMA.S_mo_506155 Set
open scoped NNReal
private theorem ext_cont {h : ℝ} (H : 0 ≤ h) (v : V h) : Continuous (extV H v) :=
  v.continuous.comp (continuous_projIcc ..)

theorem OMA.solution : type_of% @OMA.S_mo_506155.main := by
  intro h hh a L hs f hf hl
  have hc : ContractingWith (L * ⟨h, hh.le⟩) (step hh.le a f hf) := by
    refine ⟨hs, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    apply (ContinuousMap.dist_le (by positivity)).2
    intro t
    calc
      dist _ _ ≤ (L : ℝ) * dist (path hh.le a v t) (path hh.le a w t) := (hl t t.property).dist_le_mul _ _
      _ ≤ (L : ℝ) * (dist v w * h) := by
        apply mul_le_mul_of_nonneg_left _ L.property
        rw [Real.dist_eq, path, path, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub ((ext_cont _ _).intervalIntegrable ..) ((ext_cont _ _).intervalIntegrable ..), ← Real.norm_eq_abs]
        calc
          _ ≤ dist v w * |(t : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => by
            simpa only [Real.dist_eq, extV, Real.norm_eq_abs] using ContinuousMap.dist_apply_le_dist (f := v) (g := w) (projIcc 0 h hh.le x))
          _ ≤ _ := by rw [sub_zero, abs_of_nonneg t.property.1]; exact mul_le_mul_of_nonneg_left t.property.2 dist_nonneg
      _ = _ := by change _ = ((L : ℝ) * h) * dist v w; ring
  refine ⟨inferInstance, ?_, ?_, hc, ?_⟩
  · intro v t
    have d := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := (t : ℝ)) ((ext_cont hh.le v).intervalIntegrable ..) ((ext_cont hh.le v).stronglyMeasurableAtFilter _ _) (ext_cont hh.le v).continuousAt
    apply (d.const_add a).congr_deriv
    simp [extV, projIcc_of_mem, t.property]
  · intro ε he
    let k := 2 / ε
    have hk : 0 < k := by dsimp [k]; positivity
    let v : V h := ⟨fun t => Real.cos (k * t), by fun_prop⟩
    refine ⟨v, ?_, ?_⟩
    · have hb := v.norm_coe_le_norm (⟨0, le_rfl, hh.le⟩ : I h)
      simpa [v] using hb
    · intro t
      have eqi : (∫ s in 0..(t : ℝ), extV hh.le v s) = Real.sin (k * t) / k := by
        calc
          _ = ∫ s in 0..(t : ℝ), Real.cos (k * s) := by
            apply intervalIntegral.integral_congr
            intro x hx
            rw [uIcc_of_le t.property.1] at hx
            simp [extV, v, projIcc_of_mem, show x ∈ Icc 0 h from ⟨hx.1, hx.2.trans t.property.2⟩]
          _ = _ := by
            have D : ∀ x : ℝ, HasDerivAt (fun s => Real.sin (k * s) / k) (Real.cos (k * x)) x := by
              intro x
              apply (((hasDerivAt_id x).const_mul k).sin.div_const k).congr_deriv
              dsimp
              field_simp
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := (t : ℝ)) (fun x _ => D x) ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable ..)]
            simp
      rw [path, add_sub_cancel_left, eqi, abs_div, abs_of_pos hk, div_lt_iff₀ hk]
      have H' := Real.abs_sin_le_one (k * t)
      dsimp [k]; rw [mul_div_cancel₀ _ he.ne']; linarith
  · let v := ContractingWith.fixedPoint _ hc
    refine ⟨v, ?_, ?_⟩
    · intro t
      exact congrArg (fun w : V h => w t) hc.fixedPoint_isFixedPt.symm
    · intro w hw
      apply hc.fixedPoint_unique
      exact ContinuousMap.ext fun t => (hw t).symm
