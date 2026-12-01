import OMAStatements.S_mo_319154
import Mathlib

open MeasureTheory FourierTransform SchwartzMap Topology OMA.S_mo_319154

private lemma fourier_const_smul (c : ℂ) (f : R2 → ℂ) :
    𝓕 (c • f) = c • 𝓕 f := by
  ext w
  simp only [Real.fourier_eq', Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  ext v
  ring

private lemma fourierInv_const_smul (c : ℂ) (f : R2 → ℂ) :
    𝓕⁻ (c • f) = c • 𝓕⁻ f := by
  ext w
  simp only [Real.fourierInv_eq', Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  ext v
  ring

private lemma fracDeriv_smul (s c : ℝ) (u : 𝓢(R2, ℝ)) :
    fracDeriv s (c • u) = fun x => c * fracDeriv s u x := by
  ext x
  simp only [fracDeriv, smul_apply, smul_eq_mul, Complex.ofReal_mul]
  have h1 : (fun y : R2 => (c : ℂ) * (u y : ℂ)) = (c : ℂ) • (fun y : R2 => (u y : ℂ)) := rfl
  rw [h1, fourier_const_smul]
  have h2 : (fun ξ : R2 => ((‖ξ‖ ^ s : ℝ) : ℂ) * ((c : ℂ) • 𝓕 (fun y : R2 => (u y : ℂ))) ξ) =
      (c : ℂ) • (fun ξ : R2 => ((‖ξ‖ ^ s : ℝ) : ℂ) * 𝓕 (fun y : R2 => (u y : ℂ)) ξ) := by
    ext ξ
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h2, fourierInv_const_smul]
  simp [smul_eq_mul, Complex.mul_re]

private lemma gradient_const_mul (c : ℝ) (f : R2 → ℝ) (x : R2) :
    gradient (fun y => c * f y) x = c • gradient f x := by
  apply (InnerProductSpace.toDual ℝ R2).injective
  rw [toDual_gradient, map_smul, toDual_gradient]
  have hfun : (fun y => c * f y) = c • f := rfl
  rw [hfun, fderiv_const_smul_field]
  rfl

private noncomputable def bumpFn : ContDiffBump (0 : R2) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def bumpSchwartz : 𝓢(R2, ℝ) :=
  bumpFn.hasCompactSupport.toSchwartzMap bumpFn.contDiff

private noncomputable def fracDeriv2Schwartz (u : 𝓢(R2, ℝ)) : 𝓢(R2, ℝ) :=
  (𝓕⁻ (smulLeftCLM ℂ (fun ξ : R2 => ((‖ξ‖ ^ 2 : ℝ) : ℂ))
    (𝓕 (u.postcompCLM Complex.ofRealCLM)))).postcompCLM Complex.reCLM

private lemma fracDeriv2Schwartz_coe (u : 𝓢(R2, ℝ)) (x : R2) :
    fracDeriv 2 u x = fracDeriv2Schwartz u x := by
  simp only [fracDeriv, fracDeriv2Schwartz, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply]
  congr 2
  rw [SchwartzMap.fourierInv_coe]
  have htg : (fun ξ : R2 => ((‖ξ‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (Function.hasTemperateGrowth_norm_sq (H := R2))
  have h_eq : (smulLeftCLM ℂ (fun ξ : R2 => ((‖ξ‖ ^ 2 : ℝ) : ℂ))
      (𝓕 (u.postcompCLM Complex.ofRealCLM)) : R2 → ℂ) =
      fun ξ : R2 => ((‖ξ‖ ^ (2 : ℝ) : ℝ) : ℂ) • 𝓕 (fun y : R2 => (u y : ℂ)) ξ := by
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, SchwartzMap.fourier_coe]
    simp only [Real.rpow_two]
    rfl
  rw [h_eq]

private lemma bump_integral_pos :
    0 < ∫ x : R2, ‖gradient (fracDeriv 2 bumpSchwartz) x‖ ^ 2 := by
  have hfun : fracDeriv 2 bumpSchwartz = fracDeriv2Schwartz bumpSchwartz :=
    funext (fracDeriv2Schwartz_coe bumpSchwartz)
  rw [hfun]
  set w := fracDeriv2Schwartz bumpSchwartz
  have hmem : MemLp (fderivCLM ℝ R2 ℝ w) 2 volume := (fderivCLM ℝ R2 ℝ w).memLp 2 volume
  have hint_fderiv : Integrable (fun x : R2 => ‖fderivCLM ℝ R2 ℝ w x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hnorm_eq : ∀ x : R2, ‖gradient w x‖ = ‖fderivCLM ℝ R2 ℝ w x‖ := by
    intro x
    rw [SchwartzMap.fderivCLM_apply, ← toDual_gradient, LinearIsometryEquiv.norm_map]
  have hint : Integrable (fun x : R2 => ‖gradient w x‖ ^ 2) volume := by
    simpa only [hnorm_eq] using hint_fderiv
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) hint]
  have hcont_grad : Continuous (fun x : R2 => gradient w x) := by
    have hcont_fderiv : Continuous (fun x : R2 => fderiv ℝ w x) :=
      (w.smooth 2).continuous_fderiv (by norm_num)
    have h_eq : (fun x : R2 => gradient w x) =
        (InnerProductSpace.toDual ℝ R2).symm ∘ (fun x : R2 => fderiv ℝ w x) := by
      ext x
      simp [← toDual_gradient]
    rw [h_eq]
    exact (InnerProductSpace.toDual ℝ R2).symm.continuous.comp hcont_fderiv
  have hcont_sq : Continuous (fun x : R2 => ‖gradient w x‖ ^ 2) :=
    (hcont_grad.norm).pow 2
  have hopen : IsOpen (Function.support (fun x : R2 => ‖gradient w x‖ ^ 2)) :=
    hcont_sq.isOpen_support
  apply hopen.measure_pos volume
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hgrad_zero : ∀ x : R2, gradient w x = 0 := by
    intro x
    have hx : x ∉ Function.support (fun y : R2 => ‖gradient w y‖ ^ 2) := by
      rw [hne]; exact Set.notMem_empty x
    rw [Function.mem_support, not_not] at hx
    have h0 : ‖gradient w x‖ = 0 := sq_eq_zero_iff.mp hx
    exact norm_eq_zero.mp h0
  have hfderiv_zero : ∀ x : R2, fderiv ℝ w x = 0 := by
    intro x
    rw [← toDual_gradient, hgrad_zero x, map_zero]
  have hconst : ∀ x : R2, w x = w 0 :=
    fun x => is_const_of_fderiv_eq_zero (w.differentiable) hfderiv_zero x 0
  have htend : Filter.Tendsto w (Filter.cocompact R2) (nhds 0) := w.tendsto_cocompact
  have hw0 : w 0 = 0 := by
    have htend' : Filter.Tendsto (fun _ : R2 => w 0) (Filter.cocompact R2) (nhds 0) :=
      htend.congr (fun x => hconst x)
    exact tendsto_const_nhds_iff.mp htend'
  have hw_zero : ∀ x : R2, w x = 0 := fun x => (hconst x).trans hw0
  set u₀c : 𝓢(R2, ℂ) := bumpSchwartz.postcompCLM Complex.ofRealCLM
  set g : 𝓢(R2, ℂ) := smulLeftCLM ℂ (fun ξ : R2 => ((‖ξ‖ ^ 2 : ℝ) : ℂ)) (𝓕 u₀c)
  have h_conj_u : ∀ ξ : R2, starRingEnd ℂ (𝓕 u₀c (-ξ)) = 𝓕 u₀c ξ := by
    intro ξ
    rw [SchwartzMap.fourier_coe]
    simp only [Real.fourier_eq', smul_eq_mul]
    rw [← integral_conj]
    congr 1
    ext y
    simp only [map_mul, u₀c, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
      Complex.conj_ofReal]
    congr 1
    rw [← Complex.exp_conj]
    simp [inner_neg_right, Complex.conj_I, map_ofNat]
  have h_symm_g : ∀ ξ : R2, starRingEnd ℂ (g (-ξ)) = g ξ := by
    intro ξ
    have htg : (fun η : R2 => ((‖η‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth :=
      Complex.ofRealCLM.hasTemperateGrowth.comp (Function.hasTemperateGrowth_norm_sq (H := R2))
    simp only [g, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, map_mul,
      norm_neg, Complex.conj_ofReal, h_conj_u]
  have h_real_inv : ∀ x : R2, (𝓕⁻ g x).im = 0 := by
    intro x
    have hconj : starRingEnd ℂ (𝓕⁻ g x) = 𝓕⁻ g x := by
      rw [SchwartzMap.fourierInv_coe]
      simp only [Real.fourierInv_eq', smul_eq_mul]
      rw [← integral_conj]
      have hsub : (∫ v : R2, starRingEnd ℂ (Complex.exp (((2 * Real.pi * @inner ℝ R2 _ v x : ℝ) : ℂ) * Complex.I) * g v)) =
          ∫ v : R2, Complex.exp (((2 * Real.pi * @inner ℝ R2 _ (-v) x : ℝ) : ℂ) * Complex.I) * g (-v) := by
        congr 1
        ext v
        simp only [map_mul]
        congr 1
        · rw [← Complex.exp_conj]
          simp [inner_neg_left, Complex.conj_I, map_ofNat]
        · have hv := h_symm_g (-v)
          simp only [neg_neg] at hv
          exact hv
      rw [hsub]
      exact MeasureTheory.integral_neg_eq_self
        (fun v => Complex.exp (((2 * Real.pi * @inner ℝ R2 _ v x : ℝ) : ℂ) * Complex.I) * g v) volume
    exact Complex.conj_eq_iff_im.mp hconj
  have hinv_zero : ∀ x : R2, 𝓕⁻ g x = 0 := by
    intro x
    apply Complex.ext
    · simpa [w, fracDeriv2Schwartz, g, u₀c] using hw_zero x
    · exact h_real_inv x
  have hg_zero : (g : R2 → ℂ) = 0 := by
    have hinv : 𝓕 (𝓕⁻ (g : R2 → ℂ)) = g :=
      g.continuous.fourier_fourierInv_eq g.integrable (𝓕 g).integrable
    have hinv_zero' : 𝓕⁻ (g : R2 → ℂ) = 0 := funext fun x => by
      have hcoe : 𝓕⁻ (g : R2 → ℂ) x = 𝓕⁻ g x := by
        rw [← SchwartzMap.fourierInv_coe]
      rw [hcoe, hinv_zero x]
      rfl
    rw [← hinv, hinv_zero']
    ext ξ
    simp [Real.fourier_eq']
  have h0_pos : 0 < (𝓕 u₀c 0).re := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul]
    have hint_u : Integrable (fun y : R2 => (bumpSchwartz y : ℝ)) volume := bumpSchwartz.integrable
    have hre : (∫ y : R2, (u₀c y : ℂ)).re = ∫ y : R2, bumpSchwartz y := by
      have : (fun y : R2 => (u₀c y : ℂ)) = fun y => (bumpSchwartz y : ℂ) := rfl
      rw [this, integral_complex_ofReal]
      exact Complex.ofReal_re _
    rw [hre]
    have hnonneg : ∀ y : R2, 0 ≤ bumpSchwartz y := fun y => by
      change 0 ≤ bumpFn y
      exact bumpFn.nonneg
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hnonneg hint_u]
    have hopen_u : IsOpen (Function.support (fun y : R2 => bumpSchwartz y)) :=
      bumpSchwartz.continuous.isOpen_support
    apply hopen_u.measure_pos volume
    refine ⟨0, ?_⟩
    have h1 : bumpSchwartz 0 = 1 := bumpFn.one_of_mem_closedBall (by simp [bumpFn])
    simp [h1]
  have hne0 : 𝓕 u₀c 0 ≠ 0 := fun h => by rw [h] at h0_pos; simp at h0_pos
  have hcont_fu : Continuous (fun ξ : R2 => 𝓕 u₀c ξ) := (𝓕 u₀c).continuous
  have hnhds : ∀ᶠ ξ in 𝓝 (0 : R2), 𝓕 u₀c ξ ≠ 0 :=
    hcont_fu.continuousAt.eventually_ne hne0
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ, hball⟩ := hnhds
  let ξ₀ : R2 := (δ / 2) • EuclideanSpace.single 0 (1 : ℝ)
  have hξ₀_norm : ‖ξ₀‖ = δ / 2 := by
    simp [ξ₀, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ δ / 2)]
  have hξ₀_ball : dist ξ₀ 0 < δ := by
    rw [dist_zero_right, hξ₀_norm]; linarith
  have hfu_ne : 𝓕 u₀c ξ₀ ≠ 0 := hball hξ₀_ball
  have hξ₀_ne : ‖ξ₀‖ ≠ 0 := by rw [hξ₀_norm]; linarith
  have hg_at : g ξ₀ = 0 := congrFun hg_zero ξ₀
  have htg : (fun η : R2 => ((‖η‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (Function.hasTemperateGrowth_norm_sq (H := R2))
  rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, mul_eq_zero] at hg_at
  rcases hg_at with h1 | h2
  · have : ‖ξ₀‖ ^ 2 = 0 := by exact_mod_cast h1
    exact hξ₀_ne (sq_eq_zero_iff.mp this)
  · exact hfu_ne h2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319154.main) := by
  intro h
  obtain ⟨C, hC, hbound⟩ := h 4 2 (by norm_num) (by norm_num)
  set A := ∫ x : R2, ‖gradient (fracDeriv 2 bumpSchwartz) x‖ ^ 2
  set B₁ := ∫ x : R2, ‖gradient (fun y => |fracDeriv 2 bumpSchwartz y| ^ ((4 : ℝ) / 2)) x‖ ^ 2
  set B₂ := ∫ x : R2, |fracDeriv 2 bumpSchwartz x| ^ (4 : ℝ)
  have hA : 0 < A := bump_integral_pos
  have hB₁ : 0 ≤ B₁ := integral_nonneg (fun _ => sq_nonneg _)
  have hB₂ : 0 ≤ B₂ := integral_nonneg (fun _ => by positivity)
  have hden : 0 < 2 * (C * (B₁ + B₂) + 1) := by positivity
  set l := Real.sqrt (A / (2 * (C * (B₁ + B₂) + 1)))
  have hl_pos : 0 < l := Real.sqrt_pos.mpr (div_pos hA hden)
  have hl_sq : l ^ 2 = A / (2 * (C * (B₁ + B₂) + 1)) :=
    Real.sq_sqrt (div_pos hA hden).le
  have hspec := hbound (l • bumpSchwartz)
  have hLHS : ∫ x : R2, ‖gradient (fracDeriv 2 (l • bumpSchwartz)) x‖ ^ 2 = l ^ 2 * A := by
    have h1 : (fun x : R2 => ‖gradient (fracDeriv 2 (l • bumpSchwartz)) x‖ ^ 2) =
        fun x => l ^ 2 * ‖gradient (fracDeriv 2 bumpSchwartz) x‖ ^ 2 := by
      ext x
      rw [fracDeriv_smul, gradient_const_mul, norm_smul, Real.norm_of_nonneg hl_pos.le, mul_pow]
    rw [h1, integral_const_mul]
  have hRHS1 : ∫ x : R2, ‖gradient (fun y => |fracDeriv 2 (l • bumpSchwartz) y| ^ ((4 : ℝ) / 2)) x‖ ^ 2 =
      l ^ 4 * B₁ := by
    have h1 : (fun x : R2 => ‖gradient (fun y => |fracDeriv 2 (l • bumpSchwartz) y| ^ ((4 : ℝ) / 2)) x‖ ^ 2) =
        fun x => l ^ 4 * ‖gradient (fun y => |fracDeriv 2 bumpSchwartz y| ^ ((4 : ℝ) / 2)) x‖ ^ 2 := by
      ext x
      have h2 : (fun y => |fracDeriv 2 (l • bumpSchwartz) y| ^ ((4 : ℝ) / 2)) =
          fun y => l ^ 2 * |fracDeriv 2 bumpSchwartz y| ^ ((4 : ℝ) / 2) := by
        ext y
        rw [fracDeriv_smul, abs_mul, abs_of_pos hl_pos, Real.mul_rpow (hl_pos.le) (abs_nonneg _)]
        have h42 : (4 : ℝ) / 2 = (2 : ℕ) := by norm_num
        rw [h42, Real.rpow_natCast]
      rw [h2, gradient_const_mul, norm_smul, norm_pow, Real.norm_of_nonneg hl_pos.le, mul_pow]
      ring
    rw [h1, integral_const_mul]
  have hRHS2 : ∫ x : R2, |fracDeriv 2 (l • bumpSchwartz) x| ^ (4 : ℝ) = l ^ 4 * B₂ := by
    have h1 : (fun x : R2 => |fracDeriv 2 (l • bumpSchwartz) x| ^ (4 : ℝ)) =
        fun x => l ^ 4 * |fracDeriv 2 bumpSchwartz x| ^ (4 : ℝ) := by
      ext x
      rw [fracDeriv_smul, abs_mul, abs_of_pos hl_pos, Real.mul_rpow (hl_pos.le) (abs_nonneg _)]
      norm_cast
    rw [h1, integral_const_mul]
  rw [hLHS, hRHS1, hRHS2] at hspec
  have hdiv : A ≤ C * (B₁ + B₂) * l ^ 2 := by
    have h2 : l ^ 2 * A ≤ l ^ 2 * (C * (B₁ + B₂) * l ^ 2) := by
      nlinarith [sq_nonneg l]
    exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hl_pos)).mp h2
  rw [hl_sq] at hdiv
  have hlt : C * (B₁ + B₂) * (A / (2 * (C * (B₁ + B₂) + 1))) < A := by
    have hcb : 0 ≤ C * (B₁ + B₂) := by positivity
    have h1 : C * (B₁ + B₂) / (2 * (C * (B₁ + B₂) + 1)) < 1 := by
      rw [div_lt_one hden]
      linarith
    calc C * (B₁ + B₂) * (A / (2 * (C * (B₁ + B₂) + 1)))
        = (C * (B₁ + B₂) / (2 * (C * (B₁ + B₂) + 1))) * A := by ring
      _ < 1 * A := mul_lt_mul_of_pos_right h1 hA
      _ = A := one_mul A
  linarith
