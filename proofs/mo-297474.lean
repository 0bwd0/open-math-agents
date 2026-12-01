import OMAStatements.S_mo_297474
import Mathlib
open MeasureTheory Set OMA.S_mo_297474
open scoped ENNReal
private theorem layer {μ : Measure ℝ} {g : ℝ → ℝ} (hg : AEMeasurable g μ) :
    Integrable (fun x => Real.exp (g x)) μ ↔ tail μ g < ∞ := by
  have he := Real.continuous_exp.measurable.comp_aemeasurable hg
  have hl := lintegral_eq_lintegral_meas_lt μ (f := fun x => Real.exp (g x)) (ae_of_all _ fun x => (Real.exp_pos _).le) he
  have htail : (∫⁻ t : ℝ in Ioi 0, μ {x | t < Real.exp (g x)}) = tail μ g := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [Real.log_lt_iff_lt_exp ht]
  rw [← htail, ← hl]
  constructor
  · intro h
    simpa [hasFiniteIntegral_iff_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h.hasFiniteIntegral
  · intro h
    refine ⟨he.aestronglyMeasurable, ?_⟩
    simpa [hasFiniteIntegral_iff_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h

theorem OMA.solution : type_of% @OMA.S_mo_297474.main := by
  intro a b hab f p μ hf hp hpt
  have hfm : AEMeasurable f μ := (aemeasurable_restrict_iff_comap_subtype measurableSet_Ioo).mpr hf.aemeasurable
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞) < 1) hp)
  have hpr := ENNReal.toReal_pos hp0 hpt
  let E := fun (c : ℝ) => Integrable (fun x => Real.exp (c * f x)) μ
  have single (m : ℝ) (hm : 0 < m) : MemLp (fun x => m ^ f x) p μ ↔ E (p.toReal * Real.log m) := by
    have hme : AEStronglyMeasurable (fun x => m ^ f x) μ := by simp_rw [Real.rpow_def_of_pos hm]; exact (Real.continuous_exp.measurable.comp_aemeasurable (aemeasurable_const.mul hfm)).aestronglyMeasurable
    rw [← integrable_norm_rpow_iff hme hp0 hpt]
    simp only [E, Real.rpow_def_of_pos hm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
    have heq : (fun x => Real.exp (Real.log m * f x * p.toReal)) =
        (fun x => Real.exp (p.toReal * Real.log m * f x)) := by
      funext x
      congr 1
      ring
    rw [heq]
  constructor
  · intro m hm
    exact (single m hm).trans (layer (aemeasurable_const.mul hfm))
  · constructor
    · intro h n
      have allc (c : ℝ) : E c := by
        have H := (single _ (Real.exp_pos (c / p.toReal))).mp (h _ (Real.exp_pos _))
        rw [Real.log_exp] at H
        convert H using 1
        field_simp
      apply (layer (aemeasurable_const.mul hfm.abs)).mp
      change Integrable (fun x => Real.exp ((n : ℝ) * |f x|)) μ
      have hi : E (n : ℝ) := allc n
      have hj : E (-(n : ℝ)) := allc (-(n : ℝ))
      have hsum : Integrable (fun x => Real.exp ((n : ℝ) * f x) + Real.exp (-(n : ℝ) * f x)) μ := by
        convert hi.add hj using 1
        · congr 1
        · congr 1
      exact hsum.mono' (Real.continuous_exp.measurable.comp_aemeasurable (aemeasurable_const.mul hfm.abs)).aestronglyMeasurable (by
        filter_upwards with x
        calc
          ‖Real.exp ((n : ℝ) * |f x|)‖ = Real.exp ((n : ℝ) * |f x|) := by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          _ ≤ Real.exp ((n : ℝ) * f x) + Real.exp (-(n : ℝ) * f x) := by
            rcases le_total 0 (f x) with hx | hx
            · rw [abs_of_nonneg hx]
              exact le_add_of_nonneg_right (Real.exp_nonneg _)
            · rw [abs_of_nonpos hx]
              have he : (n : ℝ) * -f x = -(n : ℝ) * f x := by ring
              rw [he]
              exact le_add_of_nonneg_left (Real.exp_nonneg _))
    · intro h m hm
      let c := p.toReal * Real.log m
      obtain ⟨n, hn⟩ := exists_nat_ge |c|
      apply (single m hm).mpr
      have hi := (layer (aemeasurable_const.mul hfm.abs)).mpr (h n)
      apply hi.mono' (Real.continuous_exp.measurable.comp_aemeasurable (aemeasurable_const.mul hfm)).aestronglyMeasurable
      filter_upwards with x
      change ‖Real.exp (c * f x)‖ ≤ Real.exp ((n : ℝ) * |f x|)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc
        Real.exp (c * f x) ≤ Real.exp |c * f x| := Real.exp_le_exp.mpr (le_abs_self _)
        _ = Real.exp (|c| * |f x|) := by rw [abs_mul]
        _ ≤ Real.exp ((n : ℝ) * |f x|) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn (abs_nonneg _))
