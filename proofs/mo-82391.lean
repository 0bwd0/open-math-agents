import OMAStatements.S_mo_82391
import Mathlib

open OMA.S_mo_82391 MeasureTheory Set Filter
open scoped ENNReal FourierTransform

noncomputable section

private def schwartzOfCompactSupport (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) : SchwartzMap ℝ ℂ where
  toFun t := (φ t : ℂ)
  smooth' := Complex.ofRealCLM.contDiff.comp hφ
  decay' k n := by
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (φ t : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hφ
    have hcs : HasCompactSupport (fun t : ℝ => (φ t : ℂ)) :=
      hsupp.comp_left Complex.ofReal_zero
    have hcs_d : HasCompactSupport
        (fun x : ℝ => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun t : ℝ => (φ t : ℂ)) x‖) :=
      (hcs.iteratedFDeriv n).norm.mul_left
    have hcont : Continuous
        (fun x : ℝ => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun t : ℝ => (φ t : ℂ)) x‖) :=
      (continuous_norm.pow k).mul
        (hsm.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    obtain ⟨C, hC⟩ := hcs_d.exists_bound_of_continuous hcont
    refine ⟨C, fun x => ?_⟩
    have hx := hC x
    simpa [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) k) (norm_nonneg _))] using hx

private lemma memLp_two_comp_mul_left {F : ℝ → ℂ} (hF : MemLp F 2 volume)
    {a : ℝ} (ha : a ≠ 0) : MemLp (fun y : ℝ => F (a * y)) 2 volume := by
  have hmp : MeasurePreserving (fun y : ℝ => a * y) volume (ENNReal.ofReal |a⁻¹| • volume) :=
    ⟨measurable_const_mul a, Real.map_volume_mul_left ha⟩
  exact (hF.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hmp

private lemma fourier_indicator_laplace (g : ℝ → ℂ) (c y : ℝ) :
    𝓕 (Set.indicator (Ioi (0 : ℝ)) (fun t : ℝ => Complex.exp (-(c : ℂ) * (t : ℂ)) * g t)) y =
      laplace g ((c : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) := by
  rw [Real.fourier_eq']
  unfold laplace
  rw [← integral_indicator measurableSet_Ioi]
  congr 1
  ext t
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · simp only [Set.indicator_of_mem ht, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    change Complex.exp (↑(-2 * Real.pi * (y * t)) * Complex.I) *
        (Complex.exp (-(c : ℂ) * (t : ℂ)) * g t) =
      Complex.exp (-((c : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) * (t : ℂ)) * g t
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · simp [Set.indicator_of_notMem ht]

private lemma memLp_two_of_integrable_fourier_memLp_two (h : ℝ → ℂ)
    (hh1 : Integrable h volume) (hFh2 : MemLp (𝓕 h) 2 volume) : MemLp h 2 volume := by
  let Hhat : Lp ℂ 2 volume := hFh2.toLp (𝓕 h)
  let H2 : Lp ℂ 2 volume := 𝓕⁻ Hhat
  have hH2_mem : MemLp (H2 : ℝ → ℂ) 2 volume := Lp.memLp H2
  have hloc : LocallyIntegrable (fun t : ℝ => (H2 t : ℂ) - h t) volume :=
    (hH2_mem.locallyIntegrable (by norm_num)).sub hh1.locallyIntegrable
  have hzero : ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ t : ℝ, φ t • ((H2 t : ℂ) - h t) = 0 := by
    intro φ hφ hsupp
    let Φ : SchwartzMap ℝ ℂ := schwartzOfCompactSupport φ hφ hsupp
    have h1 : MeasureTheory.Lp.toTemperedDistribution H2 Φ = ∫ t : ℝ, (φ t : ℂ) * H2 t := by
      rw [MeasureTheory.Lp.toTemperedDistribution_apply]
      congr 1
    have h2 : MeasureTheory.Lp.toTemperedDistribution H2 Φ =
        (𝓕⁻ (MeasureTheory.Lp.toTemperedDistribution Hhat)) Φ := by
      dsimp [H2]
      exact congrArg (· Φ) (MeasureTheory.Lp.fourierInv_toTemperedDistribution_eq Hhat).symm
    have h3 : (𝓕⁻ (MeasureTheory.Lp.toTemperedDistribution Hhat)) Φ =
        ∫ y : ℝ, (𝓕⁻ (Φ : ℝ → ℂ) y) * (𝓕 h y) := by
      rw [TemperedDistribution.fourierInv_apply, MeasureTheory.Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hFh2.coeFn_toLp] with y hy
      dsimp [Hhat]
      rw [hy, SchwartzMap.fourierInv_coe]
    have h4 : ∫ y : ℝ, (𝓕⁻ (Φ : ℝ → ℂ) y) * (𝓕 h y) = ∫ t : ℝ, (Φ t) * h t := by
      have hΦ_int : Integrable (𝓕⁻ (Φ : ℝ → ℂ)) volume := by
        rw [← SchwartzMap.fourierInv_coe]
        exact (𝓕⁻ Φ).integrable
      have h_eq : (∫ y : ℝ, (𝓕 h y) * (𝓕⁻ (Φ : ℝ → ℂ) y)) =
          ∫ t : ℝ, h t * (𝓕 (𝓕⁻ (Φ : ℝ → ℂ)) t) := by
        simpa [Real.fourier_eq, VectorFourier.fourierIntegral, smul_eq_mul,
          LinearMap.mul_apply', RCLike.inner_apply, conj_trivial, mul_comm] using
          (VectorFourier.integral_fourierIntegral_smul_eq_flip
            (e := 𝐞) (L := LinearMap.mul ℝ ℝ) (ν := volume)
            Real.continuous_fourierChar continuous_mul hh1 hΦ_int)
      have h_inv : 𝓕 (𝓕⁻ (Φ : ℝ → ℂ)) = (Φ : ℝ → ℂ) :=
        Continuous.fourier_fourierInv_eq Φ.continuous Φ.integrable (𝓕 Φ).integrable
      rw [h_inv] at h_eq
      calc
        ∫ y : ℝ, (𝓕⁻ (Φ : ℝ → ℂ) y) * (𝓕 h y)
            = ∫ y : ℝ, (𝓕 h y) * (𝓕⁻ (Φ : ℝ → ℂ) y) := by
              congr 1; ext y; ring
        _ = ∫ t : ℝ, h t * (Φ t) := h_eq
        _ = ∫ t : ℝ, (Φ t) * h t := by
              congr 1; ext t; ring
    have h_eq_int : ∫ t : ℝ, (φ t : ℂ) * H2 t = ∫ t : ℝ, (φ t : ℂ) * h t := by
      calc
        ∫ t : ℝ, (φ t : ℂ) * H2 t = MeasureTheory.Lp.toTemperedDistribution H2 Φ := h1.symm
        _ = (𝓕⁻ (MeasureTheory.Lp.toTemperedDistribution Hhat)) Φ := h2
        _ = ∫ y : ℝ, (𝓕⁻ (Φ : ℝ → ℂ) y) * (𝓕 h y) := h3
        _ = ∫ t : ℝ, (Φ t) * h t := h4
        _ = ∫ t : ℝ, (φ t : ℂ) * h t := rfl
    have hi1 : Integrable (fun t : ℝ => (φ t : ℂ) * H2 t) volume :=
      MemLp.integrable_mul (Φ.memLp 2 volume) hH2_mem
    have hi2 : Integrable (fun t : ℝ => (φ t : ℂ) * h t) volume := by
      obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hφ.continuous
      exact hh1.bdd_mul (Complex.continuous_ofReal.comp hφ.continuous).aestronglyMeasurable
        (Eventually.of_forall (fun t => by simpa using hC t))
    calc
      ∫ t : ℝ, φ t • ((H2 t : ℂ) - h t)
          = ∫ t : ℝ, ((φ t : ℂ) * H2 t - (φ t : ℂ) * h t) := by
            congr 1; ext t
            rw [Complex.real_smul]
            ring
      _ = (∫ t : ℝ, (φ t : ℂ) * H2 t) - ∫ t : ℝ, (φ t : ℂ) * h t :=
            integral_sub hi1 hi2
      _ = 0 := sub_eq_zero.mpr h_eq_int
  have hae : ∀ᵐ t ∂volume, (H2 t : ℂ) - h t = 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc hzero
  have hae' : h =ᵐ[volume] (H2 : ℝ → ℂ) := by
    filter_upwards [hae] with t ht
    exact (sub_eq_zero.mp ht).symm
  exact hH2_mem.ae_eq hae'.symm

theorem OMA.solution : type_of% @OMA.S_mo_82391.main := by
  intro g f c h_int h_lap h_L2
  let h : ℝ → ℂ := Set.indicator (Ioi (0 : ℝ)) (fun t : ℝ => Complex.exp (-(c : ℂ) * (t : ℂ)) * g t)
  have hh1 : Integrable h volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr h_int
  have hFh_eq : 𝓕 h = fun y : ℝ => f ((c : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) := by
    ext y
    rw [fourier_indicator_laplace g c y, h_lap]
    simp
  have hFh2 : MemLp (𝓕 h) 2 volume := by
    rw [hFh_eq]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact memLp_two_comp_mul_left h_L2 h2pi
  have hh2 : MemLp h 2 volume := memLp_two_of_integrable_fourier_memLp_two h hh1 hFh2
  have h_main : MemLp (fun t : ℝ => Complex.exp (-(c : ℂ) * (t : ℂ)) * g t) 2 (volume.restrict (Ioi 0)) := by
    refine (hh2.restrict (Ioi 0)).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp [h, Set.indicator_of_mem ht]
  refine ⟨h_main, ?_⟩
  intro p hp1 hp2 T hT
  have h_sub : Ioc (0 : ℝ) T ⊆ Ioi (0 : ℝ) := fun t ht => ht.1
  have h_res : MemLp (fun t : ℝ => Complex.exp (-(c : ℂ) * (t : ℂ)) * g t) 2 (volume.restrict (Ioc 0 T)) :=
    h_main.mono_measure (Measure.restrict_mono h_sub le_rfl)
  have h_top : MemLp (fun t : ℝ => Complex.exp ((c : ℂ) * (t : ℂ))) ⊤ (volume.restrict (Ioc 0 T)) := by
    refine memLp_top_of_bound (by fun_prop) (max 1 (Real.exp (c * T))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hnorm : ‖Complex.exp ((c : ℂ) * (t : ℂ))‖ = Real.exp (c * t) := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re]
    rw [hnorm]
    by_cases hc : 0 ≤ c
    · exact le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hc)) (le_max_right _ _)
    · have hc' : c ≤ 0 := le_of_not_ge hc
      have hct : c * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc' ht.1.le
      exact le_trans (Real.exp_le_one_iff.mpr hct) (le_max_left _ _)
  have hg2 : MemLp g 2 (volume.restrict (Ioc 0 T)) := by
    have hmul : MemLp (fun t : ℝ => Complex.exp ((c : ℂ) * (t : ℂ)) *
        (Complex.exp (-(c : ℂ) * (t : ℂ)) * g t)) 2 (volume.restrict (Ioc 0 T)) :=
      h_res.mul h_top
    refine hmul.ae_eq (Eventually.of_forall fun t => ?_)
    rw [← mul_assoc, ← Complex.exp_add]
    simp
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) := by
    constructor
    simp [Real.volume_Ioc]
  exact hg2.mono_exponent hp2
