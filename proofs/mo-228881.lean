import OMAStatements.S_mo_228881
import Mathlib

/-!
# Proof of mo-228881: Limit and Gaussian convolution of `Φ(t / α)`

Establishes the small-`α` limit via `ProbabilityTheory.tendsto_cdf_atTop` and `tendsto_cdf_atBot`.
For the integral identity, differentiates both sides with respect to `x` using
`intervalIntegral.integral_hasDerivAt_right` and `hasDerivAt_integral_of_dominated_loc_of_deriv_le`,
completes the square with `integral_gaussian` to match derivatives, and pins the constant to `0`
as `x → +∞` via dominated convergence.
-/

namespace OMA.P_mo_228881

open OMA.S_mo_228881 MeasureTheory Filter Topology

private lemma Φ_bounds (u : ℝ) : 0 ≤ Φ u ∧ Φ u ≤ 1 :=
  ⟨ProbabilityTheory.cdf_nonneg _ u, ProbabilityTheory.cdf_le_one _ u⟩

private lemma Φ_eq_setIntegral (u : ℝ) :
    Φ u = ∫ v in Set.Iic u, ProbabilityTheory.gaussianPDFReal 0 1 v := by
  rw [Φ, ProbabilityTheory.cdf_eq_real]
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero]
  rw [MeasureTheory.measureReal_def]
  have hmeas : Measurable (fun v => ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 v)) :=
    (ProbabilityTheory.measurable_gaussianPDFReal 0 1).ennreal_ofReal
  rw [MeasureTheory.withDensity_apply _ measurableSet_Iic]
  have hpdf : ProbabilityTheory.gaussianPDF 0 (1 : NNReal) =
      fun v => ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 v) := by
    ext v
    rfl
  rw [hpdf]
  have hint : IntegrableOn (ProbabilityTheory.gaussianPDFReal 0 1) (Set.Iic u) volume :=
    (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun v => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 v)]
  exact ENNReal.toReal_ofReal (MeasureTheory.setIntegral_nonneg measurableSet_Iic fun v _ =>
    ProbabilityTheory.gaussianPDFReal_nonneg 0 1 v)

private lemma hasDerivAt_Φ (u : ℝ) :
    HasDerivAt Φ (ProbabilityTheory.gaussianPDFReal 0 1 u) u := by
  let g := ProbabilityTheory.gaussianPDFReal 0 (1 : NNReal)
  have hint : Integrable g volume := ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have hsplit : ∀ w : ℝ, Φ w = (∫ v in Set.Iic 0, g v) + ∫ v in (0 : ℝ)..w, g v := by
    intro w
    rw [Φ_eq_setIntegral]
    rcases le_total 0 w with hw | hw
    · rw [intervalIntegral.integral_of_le hw]
      have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioc 0 w = Set.Iic w := Set.Iic_union_Ioc_eq_Iic hw
      have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 w) := Set.Iic_disjoint_Ioc le_rfl
      rw [← MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn,
        hunion]
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hw]
      have hunion : Set.Iic w ∪ Set.Ioc w 0 = Set.Iic (0 : ℝ) := Set.Iic_union_Ioc_eq_Iic hw
      have hdisj : Disjoint (Set.Iic w) (Set.Ioc w 0) := Set.Iic_disjoint_Ioc le_rfl
      have heq := MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
        hint.integrableOn hint.integrableOn
      rw [hunion] at heq
      linarith
  have hcont : Continuous g := by
    unfold g ProbabilityTheory.gaussianPDFReal
    fun_prop
  have hderiv := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) hint.intervalIntegrable
    (hcont.stronglyMeasurableAtFilter volume (𝓝 u)) hcont.continuousAt
  have hderiv' := hderiv.const_add (∫ v in Set.Iic (0 : ℝ), g v)
  refine hderiv'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  exact hsplit w

private lemma pdf_0_1_eq (u : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 u =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2) := by
  simp [ProbabilityTheory.gaussianPDFReal, div_eq_mul_inv, mul_comm]

theorem main_proof :
    (∀ t : ℝ, t ≠ 0 →
      Filter.Tendsto (fun α : ℝ => s α t)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (if 0 < t then (1 : ℝ) else 0))) ∧
    (∀ (x : ℝ) {α : ℝ}, 0 < α →
      (∫ t : ℝ, s α (t - x) * Real.exp (-(t ^ 2) / 2))
        = Real.sqrt (2 * Real.pi) *
          Φ (-x / Real.sqrt (α ^ 2 + 1))) := by
  constructor
  · intro t ht
    rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
    · rw [if_neg (not_lt.mpr ht_neg.le)]
      have htend : Tendsto (fun α : ℝ => t / α) (nhdsWithin 0 (Set.Ioi 0)) atBot := by
        have hinv : Tendsto (fun α : ℝ => α⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
          tendsto_inv_nhdsGT_zero
        have hmul := hinv.const_mul_atTop_of_neg ht_neg
        simpa [div_eq_mul_inv, mul_comm] using hmul
      exact (ProbabilityTheory.tendsto_cdf_atBot _).comp htend
    · rw [if_pos ht_pos]
      have htend : Tendsto (fun α : ℝ => t / α) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        have hinv : Tendsto (fun α : ℝ => α⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
          tendsto_inv_nhdsGT_zero
        have hmul := hinv.const_mul_atTop ht_pos
        simpa [div_eq_mul_inv, mul_comm] using hmul
      exact (ProbabilityTheory.tendsto_cdf_atTop _).comp htend
  · intro x α hα
    let F : ℝ → ℝ := fun y => ∫ t : ℝ, Φ ((t - y) / α) * Real.exp (-(t ^ 2) / 2)
    let G : ℝ → ℝ := fun y => Real.sqrt (2 * Real.pi) * Φ (-y / Real.sqrt (α ^ 2 + 1))
    let D : ℝ → ℝ := fun y =>
      -(Real.sqrt (α ^ 2 + 1))⁻¹ * Real.exp (-(y ^ 2) / (2 * (α ^ 2 + 1)))
    have hsqrt2pi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    have hsqrt_a : Real.sqrt (α ^ 2 + 1) ≠ 0 := by positivity
    have hG_deriv : ∀ y : ℝ, HasDerivAt G (D y) y := by
      intro y
      have harg : HasDerivAt (fun z : ℝ => -z / Real.sqrt (α ^ 2 + 1))
          (-(Real.sqrt (α ^ 2 + 1))⁻¹) y := by
        have h1 := (hasDerivAt_id y).neg.div_const (Real.sqrt (α ^ 2 + 1))
        simpa [div_eq_mul_inv] using h1
      have hcomp := ((hasDerivAt_Φ (-y / Real.sqrt (α ^ 2 + 1))).comp y harg).const_mul
        (Real.sqrt (2 * Real.pi))
      refine hcomp.congr_deriv ?_
      rw [pdf_0_1_eq]
      have hneg_sq : -((-y / Real.sqrt (α ^ 2 + 1)) ^ 2) / 2 = -(y ^ 2) / (2 * (α ^ 2 + 1)) := by
        rw [neg_div, div_pow, neg_sq, Real.sq_sqrt (by positivity), neg_div]
        have hne : α ^ 2 + 1 ≠ 0 := by positivity
        field_simp [hne]
      rw [hneg_sq]
      simp only [D]
      field_simp [hsqrt2pi, hsqrt_a]
    have hint_gauss0 : Integrable (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) volume := by
      have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      refine h.congr (Filter.Eventually.of_forall fun t => ?_)
      congr 1
      ring
    have hΦ_cont : Continuous Φ :=
      continuous_iff_continuousAt.mpr fun u => (hasDerivAt_Φ u).continuousAt
    have hF_deriv : ∀ y : ℝ, HasDerivAt F (D y) y := by
      intro y
      let f : ℝ → ℝ → ℝ := fun z t => Φ ((t - z) / α) * Real.exp (-(t ^ 2) / 2)
      let f' : ℝ → ℝ → ℝ := fun z t =>
        (-(α⁻¹)) * ProbabilityTheory.gaussianPDFReal 0 1 ((t - z) / α) *
          Real.exp (-(t ^ 2) / 2)
      let bound : ℝ → ℝ := fun t => (α⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-(t ^ 2) / 2)
      have hf_meas : ∀ᶠ z in 𝓝 y, AEStronglyMeasurable (f z) volume := by
        refine Filter.Eventually.of_forall fun z => ?_
        have hcont : Continuous (f z) :=
          (hΦ_cont.comp ((continuous_id.sub continuous_const).div_const α)).mul
            (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const 2))
        exact hcont.aestronglyMeasurable
      have hf_int : Integrable (f y) volume := by
        refine hint_gauss0.mono' (hf_meas.self_of_nhds) (Filter.Eventually.of_forall fun t => ?_)
        dsimp only [f]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hb := Φ_bounds ((t - y) / α)
        rw [abs_of_nonneg hb.1]
        exact mul_le_of_le_one_left (Real.exp_pos _).le hb.2
      have hf'_meas : AEStronglyMeasurable (f' y) volume := by
        have hcont : Continuous (f' y) := by
          unfold f'
          simp_rw [pdf_0_1_eq]
          fun_prop
        exact hcont.aestronglyMeasurable
      have hbound_le : ∀ᵐ t ∂volume, ∀ z ∈ Metric.ball y 1, ‖f' z t‖ ≤ bound t := by
        refine Filter.Eventually.of_forall fun t z _ => ?_
        dsimp only [f', bound]
        rw [pdf_0_1_eq, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
          abs_of_pos (inv_pos.mpr hα), abs_of_pos (inv_pos.mpr (by positivity)),
          abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        have hexp1 : Real.exp (-(((t - z) / α) ^ 2) / 2) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
        calc α⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((t - z) / α) ^ 2) / 2)) *
              Real.exp (-(t ^ 2) / 2)
            ≤ α⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * 1) * Real.exp (-(t ^ 2) / 2) := by
              gcongr
          _ = α⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by ring
      have hbound_int : Integrable bound volume := hint_gauss0.const_mul _
      have hdiff : ∀ᵐ t ∂volume, ∀ z ∈ Metric.ball y 1, HasDerivAt (fun w => f w t) (f' z t) z := by
        refine Filter.Eventually.of_forall fun t z _ => ?_
        have harg : HasDerivAt (fun w => (t - w) / α) (-(α⁻¹)) z := by
          have h1 := ((hasDerivAt_const z t).sub (hasDerivAt_id z)).div_const α
          simpa [div_eq_mul_inv] using h1
        exact (((hasDerivAt_Φ ((t - z) / α)).comp z harg).mul_const
          (Real.exp (-(t ^ 2) / 2))).congr_deriv (by dsimp only [f']; ring)
      have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds y zero_lt_one)
        hf_meas hf_int hf'_meas hbound_le hbound_int hdiff
      refine hmain.2.congr_deriv ?_
      let b : ℝ := (α ^ 2 + 1) / (2 * α ^ 2)
      let shift : ℝ := y / (α ^ 2 + 1)
      have hb_pos : 0 < b := by positivity
      have hexp_eq : ∀ t : ℝ,
          f' y t = (-(α⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / (2 * (α ^ 2 + 1))))) *
            Real.exp (-b * (t - shift) ^ 2) := by
        intro t
        dsimp only [f', b, shift]
        rw [pdf_0_1_eq]
        have harg : -(((t - y) / α) ^ 2) / 2 + -(t ^ 2) / 2 =
            -(y ^ 2) / (2 * (α ^ 2 + 1)) + -((α ^ 2 + 1) / (2 * α ^ 2)) * (t - y / (α ^ 2 + 1)) ^ 2 := by
          field_simp [hα.ne', show α ^ 2 + 1 ≠ 0 by positivity]
          ring
        calc -(α⁻¹) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((t - y) / α) ^ 2) / 2)) *
              Real.exp (-(t ^ 2) / 2)
            = -(α⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
                (Real.exp (-(((t - y) / α) ^ 2) / 2) * Real.exp (-(t ^ 2) / 2)) := by ring
          _ = -(α⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
                Real.exp (-(((t - y) / α) ^ 2) / 2 + -(t ^ 2) / 2) := by rw [← Real.exp_add]
          _ = -(α⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
                Real.exp (-(y ^ 2) / (2 * (α ^ 2 + 1)) +
                  -((α ^ 2 + 1) / (2 * α ^ 2)) * (t - y / (α ^ 2 + 1)) ^ 2) := by rw [harg]
          _ = -(α⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / (2 * (α ^ 2 + 1)))) *
                Real.exp (-((α ^ 2 + 1) / (2 * α ^ 2)) * (t - y / (α ^ 2 + 1)) ^ 2) := by
                rw [Real.exp_add]; ring
      simp_rw [hexp_eq, integral_const_mul, integral_sub_right_eq_self (fun t => Real.exp (-b * t ^ 2)) shift,
        integral_gaussian b]
      have hsqrt_b : Real.sqrt (Real.pi / b) = α * Real.sqrt (2 * Real.pi) / Real.sqrt (α ^ 2 + 1) := by
        have heq : Real.pi / b = (α * Real.sqrt (2 * Real.pi) / Real.sqrt (α ^ 2 + 1)) ^ 2 := by
          dsimp only [b]
          rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp [hα.ne', show α ^ 2 + 1 ≠ 0 by positivity]
        rw [heq, Real.sqrt_sq (by positivity)]
      rw [hsqrt_b]
      simp only [D]
      field_simp [hα.ne', hsqrt2pi, hsqrt_a]
    have hconst : ∃ C : ℝ, ∀ y : ℝ, F y - G y = C := by
      have hzero : ∀ y : ℝ, deriv (fun z => F z - G z) y = 0 := fun y =>
        ((hF_deriv y).sub (hG_deriv y)).deriv.trans (sub_self _)
      have hfun := is_const_of_deriv_eq_zero (fun y => ((hF_deriv y).sub (hG_deriv y)).differentiableAt) hzero
      exact ⟨F 0 - G 0, fun y => hfun y 0⟩
    obtain ⟨C, hC⟩ := hconst
    have hF_lim : Tendsto F atTop (nhds 0) := by
      rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
      refine tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp (-(t ^ 2) / 2))
        (Filter.Eventually.of_forall fun y =>
          ((hΦ_cont.comp ((continuous_id.sub continuous_const).div_const α)).mul
            (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const 2))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => Filter.Eventually.of_forall fun t => ?_)
        hint_gauss0 (Filter.Eventually.of_forall fun t => ?_)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hb := Φ_bounds ((t - y) / α)
        rw [abs_of_nonneg hb.1]
        exact mul_le_of_le_one_left (Real.exp_pos _).le hb.2
      · have harg : Tendsto (fun y : ℝ => (t - y) / α) atTop atBot := by
          have hsub : Tendsto (fun y : ℝ => t - y) atTop atBot := by
            simpa [sub_eq_add_neg] using
              (tendsto_const_nhds (x := t)).add_atBot tendsto_neg_atTop_atBot
          simpa [div_eq_mul_inv] using hsub.atBot_mul_const (inv_pos.mpr hα)
        have hlim := ((ProbabilityTheory.tendsto_cdf_atBot (ProbabilityTheory.gaussianReal 0 1)).comp harg).mul_const
          (Real.exp (-(t ^ 2) / 2))
        simpa [Φ] using hlim
    have hG_lim : Tendsto G atTop (nhds 0) := by
      have harg : Tendsto (fun y : ℝ => -y / Real.sqrt (α ^ 2 + 1)) atTop atBot := by
        have hneg : Tendsto (fun y : ℝ => -y) atTop atBot := tendsto_neg_atTop_atBot
        simpa [div_eq_mul_inv] using hneg.atBot_mul_const (inv_pos.mpr (by positivity : 0 < Real.sqrt (α ^ 2 + 1)))
      have hlim := ((ProbabilityTheory.tendsto_cdf_atBot (ProbabilityTheory.gaussianReal 0 1)).comp harg).const_mul
        (Real.sqrt (2 * Real.pi))
      simpa [G, Φ, mul_zero] using hlim
    have hC_lim : Tendsto (fun y => F y - G y) atTop (nhds 0) := by
      simpa using hF_lim.sub hG_lim
    have hC0 : C = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr fun y => (hC y).symm) hC_lim
    have hx := hC x
    rw [hC0, sub_eq_zero] at hx
    simpa [F, G, s] using hx

end OMA.P_mo_228881

theorem OMA.solution : type_of% @OMA.S_mo_228881.main := OMA.P_mo_228881.main_proof
