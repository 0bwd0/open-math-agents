import OMAStatements.S_mo_449875
import Mathlib

open MeasureTheory Set Filter Topology

namespace Sn2Lap

lemma p_integrable : Integrable OMA.S_mo_449875.p := by
  have h1 : IntegrableOn OMA.S_mo_449875.p (Iic 0) := by
    have : IntegrableOn (fun x : ℝ => (1/2:ℝ) * Real.exp x) (Iic 0) :=
      Integrable.const_mul (integrableOn_exp_Iic (0:ℝ)) _
    refine IntegrableOn.congr_fun this (fun x hx => ?_) measurableSet_Iic
    simp only [OMA.S_mo_449875.p]
    rw [abs_of_nonpos hx, neg_neg]
  have h2 : IntegrableOn OMA.S_mo_449875.p (Ioi 0) := by
    have : IntegrableOn (fun x : ℝ => (1/2:ℝ) * Real.exp (-x)) (Ioi 0) := by
      have h := Integrable.const_mul (exp_neg_integrableOn_Ioi (0:ℝ) one_pos) (1/2:ℝ)
      simp only [neg_mul, one_mul] at h
      exact h
    refine IntegrableOn.congr_fun this (fun x hx => ?_) measurableSet_Ioi
    simp only [OMA.S_mo_449875.p]
    rw [abs_of_pos hx]
  have := h1.union h2
  rw [Iic_union_Ioi] at this
  simpa using this

lemma p_int : ∫ x, OMA.S_mo_449875.p x ∂volume = 1 := by
  rw [← integral_add_compl (s := Iic (0:ℝ)) measurableSet_Iic p_integrable]
  have hc : (Iic (0:ℝ))ᶜ = Ioi 0 := by ext x; simp
  rw [hc]
  have e1 : ∫ x in Iic (0:ℝ), OMA.S_mo_449875.p x = 1/2 := by
    have : ∫ x in Iic (0:ℝ), OMA.S_mo_449875.p x = ∫ x in Iic (0:ℝ), (1/2:ℝ) * Real.exp x := by
      refine setIntegral_congr_fun measurableSet_Iic (fun x hx => ?_)
      simp only [OMA.S_mo_449875.p]
      rw [abs_of_nonpos hx, neg_neg]
    rw [this, integral_const_mul, integral_exp_Iic_zero]; norm_num
  have e2 : ∫ x in Ioi (0:ℝ), OMA.S_mo_449875.p x = 1/2 := by
    have : ∫ x in Ioi (0:ℝ), OMA.S_mo_449875.p x = ∫ x in Ioi (0:ℝ), (1/2:ℝ) * Real.exp (-x) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
      simp only [OMA.S_mo_449875.p]
      rw [abs_of_pos hx]
    rw [this, integral_const_mul, integral_exp_neg_Ioi_zero]; norm_num
  rw [e1, e2]; norm_num

lemma p_nd : ¬ DifferentiableAt ℝ OMA.S_mo_449875.p 0 := by
  intro h
  have h2 : DifferentiableAt ℝ (fun x => -Real.log (2 * OMA.S_mo_449875.p x)) 0 := by
    refine DifferentiableAt.neg (DifferentiableAt.log (h.const_mul 2) ?_)
    simp [OMA.S_mo_449875.p]
  have : (fun x : ℝ => -Real.log (2 * OMA.S_mo_449875.p x)) = fun x => |x| := by
    funext x
    simp only [OMA.S_mo_449875.p]
    rw [← mul_assoc, show (2:ℝ) * (1/2) = 1 by norm_num, one_mul, Real.log_exp, neg_neg]
  rw [this] at h2
  exact not_differentiableAt_abs_zero h2


lemma key (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∫ x, ((1 / 2 : ℝ) * deriv (deriv φ) x + OMA.S_mo_449875.b x * deriv φ x) *
      OMA.S_mo_449875.p x ∂volume = 0 := by
  have hg : ContDiff ℝ 1 (deriv φ) := by
    have := hφ.iterate_deriv' 1 1
    simpa using this
  have hg' : Continuous (deriv (deriv φ)) := hg.continuous_deriv le_rfl
  have hgc : HasCompactSupport (deriv φ) := hc.deriv
  have hgc' : HasCompactSupport (deriv (deriv φ)) := hgc.deriv
  have hgd : ∀ x, HasDerivAt (deriv φ) (deriv (deriv φ) x) x := fun x =>
    (hg.differentiable one_ne_zero x).hasDerivAt
  -- integrand
  set h : ℝ → ℝ := fun x => ((1 / 2 : ℝ) * deriv (deriv φ) x + OMA.S_mo_449875.b x * deriv φ x) *
      OMA.S_mo_449875.p x with hh
  have hbm : Measurable OMA.S_mo_449875.b := by
    unfold OMA.S_mo_449875.b
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const)
  have hpc : Continuous OMA.S_mo_449875.p := by
    unfold OMA.S_mo_449875.p; fun_prop
  have hmeas : Measurable h := by
    have := hg.continuous.measurable
    have := hg'.measurable
    have := hpc.measurable
    simp only [hh]
    fun_prop
  have hsupp : HasCompactSupport h := by
    refine HasCompactSupport.of_support_subset_isCompact (K := tsupport (deriv φ) ∪ tsupport (deriv (deriv φ))) (hgc.isCompact.union hgc'.isCompact) ?_
    intro x hx
    by_contra hn
    simp only [mem_union, not_or] at hn
    apply hx
    have h1 : deriv φ x = 0 := image_eq_zero_of_notMem_tsupport hn.1
    have h2 : deriv (deriv φ) x = 0 := image_eq_zero_of_notMem_tsupport hn.2
    simp [hh, h1, h2]
  have hbd : ∃ C, ∀ x, ‖h x‖ ≤ C := by
    obtain ⟨C1, hC1⟩ := hg.continuous.bounded_above_of_compact_support hgc
    obtain ⟨C2, hC2⟩ := hg'.bounded_above_of_compact_support hgc'
    refine ⟨(1/2 * C2 + 1/2 * C1) * (1/2), fun x => ?_⟩
    have hb : ‖OMA.S_mo_449875.b x‖ ≤ 1/2 := by
      unfold OMA.S_mo_449875.b
      split_ifs <;> norm_num
    have hp : ‖OMA.S_mo_449875.p x‖ ≤ 1/2 := by
      unfold OMA.S_mo_449875.p
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
      linarith
    have h1 := hC1 x
    have h2 := hC2 x
    simp only [hh, norm_mul]
    have hA : ‖(1 / 2 : ℝ) * deriv (deriv φ) x + OMA.S_mo_449875.b x * deriv φ x‖ ≤ 1/2 * C2 + 1/2 * C1 := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Real.norm_eq_abs (1/2:ℝ), abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; linarith
      · rw [norm_mul]; nlinarith [norm_nonneg (OMA.S_mo_449875.b x), norm_nonneg (deriv φ x)]
    exact mul_le_mul hA hp (norm_nonneg _) (by linarith [norm_nonneg ((1 / 2 : ℝ) * deriv (deriv φ) x + OMA.S_mo_449875.b x * deriv φ x)])
  have hint : Integrable h := by
    obtain ⟨C, hC⟩ := hbd
    have : IntegrableOn h (tsupport h) := by
      refine Measure.integrableOn_of_bounded (M := C) hsupp.isCompact.measure_lt_top.ne hmeas.aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall hC
    exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport h)).mp this
  have hexp : ∀ x, HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    intro x
    exact ((hasDerivAt_neg x).exp).congr_deriv (by ring)
  have hexp2 : ∀ x, HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp x) x := fun x => Real.hasDerivAt_exp x
  have hF1 : ∀ x, HasDerivAt (fun y => Real.exp (-y) * deriv φ y)
      (Real.exp (-x) * (deriv (deriv φ) x - deriv φ x)) x := by
    intro x
    have := (hexp x).mul (hgd x)
    exact this.congr_deriv (by ring)
  have hF2 : ∀ x, HasDerivAt (fun y => Real.exp y * deriv φ y)
      (Real.exp x * (deriv (deriv φ) x + deriv φ x)) x := by
    intro x
    have := (hexp2 x).mul (hgd x)
    exact this.congr_deriv (by ring)
  have hk1 : Continuous (fun x => Real.exp (-x) * (deriv (deriv φ) x - deriv φ x)) := by
    have := hg.continuous
    fun_prop
  have hk2 : Continuous (fun x => Real.exp x * (deriv (deriv φ) x + deriv φ x)) := by
    have := hg.continuous
    fun_prop
  have hs1 : HasCompactSupport (fun x => Real.exp (-x) * (deriv (deriv φ) x - deriv φ x)) :=
    (hgc'.sub hgc).mul_left
  have hs2 : HasCompactSupport (fun x => Real.exp x * (deriv (deriv φ) x + deriv φ x)) :=
    (hgc'.add hgc).mul_left
  have hz1 : HasCompactSupport (fun x => Real.exp (-x) * deriv φ x) := hgc.mul_left
  have hz2 : HasCompactSupport (fun x => Real.exp x * deriv φ x) := hgc.mul_left
  have ht : ∀ f : ℝ → ℝ, HasCompactSupport f → Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0) := by
    intro f hf
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hf
    exact ⟨(hf.filter_mono atTop_le_cocompact).tendsto, (hf.filter_mono atBot_le_cocompact).tendsto⟩
  have hc1 : Continuous (fun y => Real.exp (-y) * deriv φ y) := by
    have := hg.continuous
    fun_prop
  have hc2 : Continuous (fun y => Real.exp y * deriv φ y) := by
    have := hg.continuous
    fun_prop
  have hI1 : ∫ x in Ioi (0:ℝ), Real.exp (-x) * (deriv (deriv φ) x - deriv φ x) = - deriv φ 0 := by
    have := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
      (f := fun y => Real.exp (-y) * deriv φ y)
      (f' := fun x => Real.exp (-x) * (deriv (deriv φ) x - deriv φ x))
      hc1.continuousWithinAt (fun x _ => hF1 x) (hk1.integrable_of_hasCompactSupport hs1).integrableOn
      (ht _ hz1).1
    simpa using this
  have hI2 : ∫ x in Iic (0:ℝ), Real.exp x * (deriv (deriv φ) x + deriv φ x) = deriv φ 0 := by
    have := integral_Iic_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
      (f := fun y => Real.exp y * deriv φ y)
      (f' := fun x => Real.exp x * (deriv (deriv φ) x + deriv φ x))
      hc2.continuousWithinAt (fun x _ => hF2 x) (hk2.integrable_of_hasCompactSupport hs2).integrableOn
      (ht _ hz2).2
    simpa using this
  have hA : ∫ x in Ioi (0:ℝ), h x = -(1/4) * deriv φ 0 := by
    have : ∫ x in Ioi (0:ℝ), h x = ∫ x in Ioi (0:ℝ), (1/4:ℝ) * (Real.exp (-x) * (deriv (deriv φ) x - deriv φ x)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
      have hx' : 0 < x := hx
      have hb : OMA.S_mo_449875.b x = -(1/2) := by
        unfold OMA.S_mo_449875.b
        rw [if_neg (by linarith), if_neg (by linarith)]
      simp only [hh, OMA.S_mo_449875.p, hb, abs_of_pos hx']
      ring
    rw [this, integral_const_mul, hI1]; ring
  have hB : ∫ x in Iic (0:ℝ), h x = (1/4) * deriv φ 0 := by
    have e : ∫ x in Iic (0:ℝ), h x = ∫ x in Iio (0:ℝ), h x := (setIntegral_congr_set Iio_ae_eq_Iic).symm
    have : ∫ x in Iio (0:ℝ), h x = ∫ x in Iio (0:ℝ), (1/4:ℝ) * (Real.exp x * (deriv (deriv φ) x + deriv φ x)) := by
      refine setIntegral_congr_fun measurableSet_Iio (fun x hx => ?_)
      have hx' : x < 0 := hx
      have hb : OMA.S_mo_449875.b x = (1/2) := by
        unfold OMA.S_mo_449875.b
        rw [if_pos hx']
      simp only [hh, OMA.S_mo_449875.p, hb, abs_of_neg hx', neg_neg]
      ring
    have e2 : ∫ x in Iio (0:ℝ), (1/4:ℝ) * (Real.exp x * (deriv (deriv φ) x + deriv φ x)) = ∫ x in Iic (0:ℝ), (1/4:ℝ) * (Real.exp x * (deriv (deriv φ) x + deriv φ x)) :=
      setIntegral_congr_set Iio_ae_eq_Iic
    rw [e, this, e2, integral_const_mul, hI2]
  rw [← integral_add_compl (s := Iic (0:ℝ)) measurableSet_Iic hint]
  have hc : (Iic (0:ℝ))ᶜ = Ioi 0 := by ext x; simp
  rw [hc, hA, hB]; ring

end Sn2Lap

theorem OMA.solution : type_of% @OMA.S_mo_449875.main := by
  refine ⟨fun x => ?_, Sn2Lap.p_int, Sn2Lap.p_nd, fun φ hφ hc => Sn2Lap.key φ hφ hc⟩
  unfold OMA.S_mo_449875.p
  positivity
