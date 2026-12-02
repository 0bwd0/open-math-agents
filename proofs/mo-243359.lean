import OMAStatements.S_mo_243359

/- Crux: For every real A > 0 there exists an integrable f : Space 1 → ℂ
   such that for every x : Space 1, ‖f x‖ ≤ 1, and for every ξ : Space 1
   with ‖ξ‖ < 1, A ≤ ‖𝓕 f ξ‖. -/

open OMA.S_mo_243359 MeasureTheory
open scoped ContDiff ENNReal FourierTransform SchwartzMap

private lemma chirp (A : ℝ) (hA : 0 < A) :
    ∃ f : Space 1 → ℂ, Integrable f ∧ (∀ x, ‖f x‖ ≤ 1) ∧
      ∀ ξ ∈ Metric.ball (0 : Space 1) 1, A ≤ ‖𝓕 f ξ‖ := by
  let a : ℝ := A / Real.exp (-Real.pi)
  let z : ℂ := 1 + (a ^ 2 : ℝ) * Complex.I
  have hzre : z.re = 1 := by
    simp only [z, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.I_re,
      mul_zero, add_zero]
  have hzim : z.im = a ^ 2 := by
    simp only [z, Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, Complex.I_im,
      mul_one, zero_add]
  have hz : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hzre
    norm_num at hzre
  let b : ℂ := (Real.pi : ℂ) / z
  have hb : 0 < b.re := by
    rw [show b = (Real.pi : ℂ) * z⁻¹ by exact div_eq_mul_inv _ _,
      Complex.re_ofReal_mul, Complex.inv_re, hzre]
    exact mul_pos Real.pi_pos (div_pos one_pos (Complex.normSq_pos.mpr hz))
  have hquot : (Real.pi : ℂ) / b = z := by
    dsimp [b]
    field_simp [hz, Real.pi_ne_zero]
  let f : Space 1 → ℂ := fun x ↦ Complex.exp (-b * (‖x‖ : ℂ)^2)
  refine ⟨f, ?_, ?_, ?_⟩
  · simpa [f] using
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : Space 1))
  · intro x
    have h : (-b * (‖x‖ : ℂ)^2).re = -b.re * ‖x‖^2 := by
      rw [← Complex.ofReal_pow, Complex.re_mul_ofReal, Complex.neg_re]
    rw [show f x = _ from rfl, Complex.norm_exp, h, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (sq_nonneg _)
  · intro ξ hξ
    have hξ' : ‖ξ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hξ
    have hξsq : ‖ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ξ]
    have hexp : (-((Real.pi : ℂ)^2) * (‖ξ‖ : ℂ)^2 / b).re = -Real.pi * ‖ξ‖^2 := by
      have heq : -((Real.pi : ℂ)^2) * (‖ξ‖ : ℂ)^2 / b =
          (-(Real.pi : ℂ) * (‖ξ‖ : ℂ)^2) * ((Real.pi : ℂ) / b) := by
        simp only [div_eq_mul_inv]
        ring
      rw [heq, hquot, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul, hzre, mul_one]
    have hzbound : a ^ 2 ≤ ‖z‖ := by
      simpa [hzim, abs_of_nonneg (sq_nonneg a)] using Complex.abs_im_le_norm z
    have hroot : a ≤ ‖z‖ ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by positivity) (norm_nonneg _)).mpr hzbound
    have hdim : Module.finrank ℝ (Space 1) = 1 := finrank_euclideanSpace_fin
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [show 𝓕 f ξ = _ from fourier_gaussian_innerProductSpace hb ξ,
      hdim, Nat.cast_one, hquot, norm_mul, hhalf, Complex.norm_cpow_real, Complex.norm_exp, hexp]
    calc
      A = a * Real.exp (-Real.pi) := (div_mul_cancel₀ _ (Real.exp_ne_zero _)).symm
      _ ≤ ‖z‖ ^ (1 / 2 : ℝ) * Real.exp (-Real.pi * ‖ξ‖ ^ 2) := by
        apply mul_le_mul hroot (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
        nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hξsq)]

private lemma volume_ball_one_dim (x : Space 1) (r : ℝ) :
    volume (Metric.ball x r) = ENNReal.ofReal (2 * r) := by
  have hdim : Module.finrank ℝ (Space 1) = 2 * 0 + 1 := finrank_euclideanSpace_fin
  rw [InnerProductSpace.volume_ball_of_dim_odd hdim, hdim]
  norm_num [mul_comm]
  rw [ENNReal.ofReal_mul' (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma zero_hypersurface : SmoothHypersurface ({0} : Set (Space 1)) := by
  let e : Space 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  intro x hx
  refine ⟨Set.univ, e, isOpen_univ, Set.mem_univ _, e.contDiff.contDiffOn, ?_, ?_⟩
  · ext y
    simp
  · intro y _
    change fderiv ℝ (e.toContinuousLinearMap : Space 1 → ℝ) y ≠ 0
    rw [e.toContinuousLinearMap.fderiv]
    intro he
    have h := congrArg (fun g : Space 1 →L[ℝ] ℝ => g (e.symm 1)) he
    change e (e.symm 1) = 0 at h
    simp at h

private lemma zero_local : LocalEstimate ({0} : Set (Space 1)) ∞ 1 1 := by
  refine ⟨4, by norm_num, ?_⟩
  intro R hR x f hs hc hsub
  let B := Metric.ball x R
  let U := Metric.ball (0 : Space 1) R⁻¹
  let ν : Measure (Space 1) := volume.restrict B
  let μ : Measure (Space 1) := volume.restrict U
  rw [Metric.thickening_singleton]
  change eLpNorm (𝓕 f) 1 μ ≤ restrictionScale 1 1 4 R * eLpNorm f ∞ ν
  have hf : Integrable f := hs.continuous.integrable_of_hasCompactSupport hc
  have hnorm : ∫ x, ‖f x‖ = ∫ x, ‖f x‖ ∂ν := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hy' : f y = 0 := by
      by_contra hn
      exact hy (hsub (subset_tsupport _ hn))
    simp [hy']
  have hfourier (w : Space 1) : ‖𝓕 f w‖ ≤ ∫ x, ‖f x‖ ∂ν := by
    rw [← hnorm]
    exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have hcomp : eLpNorm f 1 ν ≤ eLpNorm f ∞ ν * ν Set.univ := by
    simpa using (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := ν)
      (p := 1) (q := ∞) le_top hf.restrict.aestronglyMeasurable)
  have hball : μ Set.univ * ν Set.univ = ENNReal.ofReal 4 := by
    simp only [μ, ν, B, U, Measure.restrict_apply_univ, volume_ball_one_dim]
    rw [← ENNReal.ofReal_mul (by positivity), show 2 * R⁻¹ * (2 * R) = 4 by
      field_simp [hR.ne']; ring]
  calc
    eLpNorm (𝓕 f) 1 μ ≤ μ Set.univ * ENNReal.ofReal (∫ x, ‖f x‖ ∂ν) := by
      simpa using (eLpNorm_le_of_ae_bound (p := 1) (μ := μ)
        (Filter.Eventually.of_forall hfourier))
    _ = μ Set.univ * eLpNorm f 1 ν := by
      rw [ofReal_integral_norm_eq_lintegral_enorm hf.restrict, eLpNorm_one_eq_lintegral_enorm]
    _ ≤ μ Set.univ * (eLpNorm f ∞ ν * ν Set.univ) := by gcongr
    _ = (μ Set.univ * ν Set.univ) * eLpNorm f ∞ ν := by ac_rfl
    _ = restrictionScale 1 1 4 R * eLpNorm f ∞ ν := by
      rw [hball]
      simp [restrictionScale]

private lemma fourier_representative {f : Space 1 → ℂ} (hf : Integrable f)
    {F : Lp ℂ ∞ (volume : Measure (Space 1))} [Fact (1 ≤ (∞ : ℝ≥0∞))]
    (hF : (F : Space 1 → ℂ) =ᵐ[volume] f)
    {U : Set (Space 1)} (hU : IsOpen U)
    {g : Lp ℂ 1 ((volume : Measure (Space 1)).restrict U)}
    (hg : ∀ φ : SchwartzMap (Space 1) ℂ, HasCompactSupport (⇑φ) → tsupport (⇑φ) ⊆ U →
      (𝓕 (Lp.toTemperedDistribution F)) φ = ∫ ξ, φ ξ * g ξ ∂volume.restrict U) :
    𝓕 f =ᵐ[volume.restrict U] (g : Space 1 → ℂ) := by
  let μ : Measure (Space 1) := volume.restrict U
  have hfc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  have hgint : Integrable (g : Space 1 → ℂ) μ :=
    memLp_one_iff_integrable.mp (Lp.memLp g)
  have hfloc : LocallyIntegrable (𝓕 f) μ := hfc.locallyIntegrable
  have hgloc : LocallyIntegrable (g : Space 1 → ℂ) μ := hgint.locallyIntegrable
  have hloc : LocallyIntegrableOn (𝓕 f - (g : Space 1 → ℂ)) U volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hfloc.sub hgloc)
  have hpair (φ : SchwartzMap (Space 1) ℂ) (hc : HasCompactSupport (⇑φ))
      (hsub : tsupport (⇑φ) ⊆ U) : (∫ x, φ x * 𝓕 f x ∂μ) = ∫ x, φ x * g x ∂μ := by
    calc
      (∫ x, φ x * 𝓕 f x ∂μ) = ∫ x, φ x * 𝓕 f x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have hzero : φ x = 0 := by
          by_contra hn
          exact hx (hsub (subset_tsupport _ hn))
        simp [hzero]
      _ = ∫ x, (𝓕 φ) x * f x := by
        have hs := VectorFourier.integral_fourierIntegral_smul_eq_flip
          (L := innerₗ (Space 1)) (ν := volume)
          Real.continuous_fourierChar continuous_inner hf φ.integrable
        calc
          _ = ∫ x, 𝓕 f x * φ x := by simp only [mul_comm]
          _ = ∫ x, f x * (𝓕 φ) x := by
            simpa only [flip_innerₗ, smul_eq_mul, SchwartzMap.fourier_coe] using! hs
          _ = _ := by simp only [mul_comm]
      _ = (𝓕 (Lp.toTemperedDistribution F)) φ := by
        rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
        apply integral_congr_ae
        filter_upwards [hF] with x hx
        simp [hx, smul_eq_mul]
      _ = ∫ x, φ x * g x ∂μ := hg φ hc hsub
  have hzero := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
    intro w hw hc hsub
    have hc' : HasCompactSupport (Complex.ofRealCLM ∘ w) := hc.comp_left rfl
    have hw' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ w) := Complex.ofRealCLM.contDiff.comp hw
    let φ := hc'.toSchwartzMap hw'
    have hsub' : tsupport (⇑φ) ⊆ U := by
      change tsupport (Complex.ofRealCLM ∘ w) ⊆ U
      exact (tsupport_comp_subset rfl w).trans hsub
    have hwout (x : Space 1) (hx : x ∉ U) : w x = 0 := by
      by_contra hn
      exact hx (hsub (subset_tsupport _ hn))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      (fun x hx ↦ by rw [hwout x hx, zero_smul])]
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (hfloc.integrable_smul_left_of_hasCompactSupport hw.continuous hc)
      (hgloc.integrable_smul_left_of_hasCompactSupport hw.continuous hc), sub_eq_zero]
    exact hpair φ hc' hsub')
  rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
  filter_upwards [hzero] with x hx hxU
  exact sub_eq_zero.mp (hx hxU)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243359.main) := by
  intro h
  have hg := h 1 (by norm_num) {0} zero_hypersurface ∞ 1 (by simp) le_rfl
    1 (by norm_num) (by simp) (by simp) zero_local
  obtain ⟨C, hC, hglobal⟩ := hg
  let : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨by simp⟩
  obtain ⟨f, hf, hfnorm, hfreq⟩ := chirp C hC
  have B := memLp_top_of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall hfnorm)
  let F := B.toLp f
  have hF : (F : Space 1 → ℂ) =ᵐ[volume] f := B.coeFn_toLp
  have hFnorm : eLpNorm (F : Space 1 → ℂ) ∞ volume ≤ 1 := by
    rw [eLpNorm_congr_ae hF]
    simpa using (eLpNorm_le_of_ae_bound (p := ∞) (μ := volume)
      (Filter.Eventually.of_forall hfnorm))
  obtain ⟨g, hgnorm, hgpair⟩ := hglobal 1 (by norm_num) F
  let U := Metric.thickening (1 : ℝ)⁻¹ ({0} : Set (Space 1))
  let μ : Measure (Space 1) := volume.restrict U
  have hU : U = Metric.ball (0 : Space 1) 1 := by
    simp [U, Metric.thickening_singleton]
  have hUopen : IsOpen U := hU.symm ▸ Metric.isOpen_ball
  have hrep := fourier_representative (F := F) (U := U) (g := g) hf hF hUopen hgpair
  have hlow : ENNReal.ofReal C * μ Set.univ ≤ eLpNorm (g : Space 1 → ℂ) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [hrep, ae_restrict_mem (μ := volume) hUopen.measurableSet] with x hx hxU
    rw [← hx, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hfreq x (hU ▸ hxU))
  have hupper : eLpNorm (g : Space 1 → ℂ) 1 μ ≤ ENNReal.ofReal C := by
    refine hgnorm.trans ?_
    simp only [restrictionScale, inv_one, ENNReal.toReal_one, sub_self, Real.rpow_zero, mul_one]
    simpa only [mul_one] using
      (show ENNReal.ofReal C * eLpNorm (F : Space 1 → ℂ) ∞ volume ≤ ENNReal.ofReal C * 1 by
        gcongr)
  have hvol : μ Set.univ = ENNReal.ofReal 2 := by
    simp [μ, hU, volume_ball_one_dim]
  have hbad := hlow.trans hupper
  rw [hvol, ← ENNReal.ofReal_mul hC.le, ENNReal.ofReal_le_ofReal_iff hC.le] at hbad
  linarith
