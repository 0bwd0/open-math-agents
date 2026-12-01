import OMAStatements.S_mo_154533
import Mathlib

open MeasureTheory Filter Set

private lemma norm_Gamma_half_add_mul_I (y : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |y|) := by
  set s : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I
  have hconj : starRingEnd ℂ s = 1 - s := by
    apply Complex.ext
    · simp [s]; ring
    · simp [s]
  have hsin : Complex.sin ((Real.pi : ℂ) * s) = (Real.cosh (y * Real.pi) : ℂ) := by
    have harg : (Real.pi : ℂ) * s = ((y * Real.pi : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) / 2 := by
      simp [s]
      ring
    rw [harg, Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hsq : ‖Complex.Gamma s‖ ^ 2 = Real.pi / Real.cosh (y * Real.pi) := by
    have h1 : ‖Complex.Gamma s‖ ^ 2 = ‖Complex.Gamma s * Complex.Gamma (1 - s)‖ := by
      rw [sq, norm_mul, ← hconj, Complex.Gamma_conj, Complex.norm_conj]
    rw [h1, Complex.Gamma_mul_Gamma_one_sub, hsin, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (Real.cosh_pos _).le]
  have hcosh : Real.exp (Real.pi * |y|) / 2 ≤ Real.cosh (y * Real.pi) := by
    rw [Real.cosh_eq]
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy, mul_comm Real.pi y]
      linarith [Real.exp_pos (-(y * Real.pi))]
    · rw [abs_of_nonpos hy]
      have heq : Real.pi * -y = -(y * Real.pi) := by ring
      rw [heq]
      linarith [Real.exp_pos (y * Real.pi)]
  have hsq_le : ‖Complex.Gamma s‖ ^ 2 ≤
      (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |y|)) ^ 2 := by
    rw [hsq, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    have hexp : (2 : ℕ) * (-(Real.pi / 2) * |y|) = -(Real.pi * |y|) := by push_cast; ring
    rw [hexp, Real.exp_neg, ← div_eq_mul_inv]
    rw [div_le_div_iff₀ (Real.cosh_pos _) (Real.exp_pos _)]
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    nlinarith
  have hrhs : 0 ≤ Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |y|) := by positivity
  nlinarith [norm_nonneg (Complex.Gamma s)]

private lemma integrable_exp_neg_abs :
    Integrable (fun y : ℝ => Real.exp (-(Real.pi / 2) * |y|)) := by
  have hpos : 0 < Real.pi / 2 := by positivity
  have hIoi : IntegrableOn (fun y : ℝ => Real.exp (-(Real.pi / 2) * |y|)) (Ioi 0) := by
    refine (exp_neg_integrableOn_Ioi 0 hpos).congr_fun (fun y hy => ?_) measurableSet_Ioi
    rw [abs_of_pos hy]
  have hIio : IntegrableOn (fun y : ℝ => Real.exp (-(Real.pi / 2) * |y|)) (Iio 0) := by
    have h0 : IntegrableOn (fun y : ℝ => Real.exp (-(Real.pi / 2) * y)) (Ioi (-(0 : ℝ))) := by
      rw [neg_zero]
      exact exp_neg_integrableOn_Ioi 0 hpos
    have hneg : IntegrableOn (fun y : ℝ => Real.exp (-(Real.pi / 2) * (-y))) (Iio 0) :=
      h0.comp_neg_Iio
    refine hneg.congr_fun (fun y hy => ?_) measurableSet_Iio
    rw [abs_of_neg hy]
  have hzero : IntegrableOn (fun y : ℝ => Real.exp (-(Real.pi / 2) * |y|)) {0} :=
    integrableOn_singleton (by simp) (by simp)
  have huniv : (Iio (0 : ℝ) ∪ {0}) ∪ Ioi 0 = univ := by
    ext y
    simp only [mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, mem_univ, iff_true]
    rcases lt_trichotomy y 0 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  rw [← integrableOn_univ, ← huniv]
  exact (hIio.union hzero).union hIoi

private lemma verticalIntegrable_Gamma_sub_one :
    Complex.VerticalIntegrable (fun s : ℂ => Complex.Gamma (s - 1)) (3 / 2) := by
  show Integrable (fun y : ℝ => Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1))
  have hcont : Continuous (fun y : ℝ => Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1)) := by
    refine continuous_iff_continuousAt.mpr (fun y => ?_)
    have hdiff : DifferentiableAt ℂ Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1) := by
      apply Complex.differentiableAt_Gamma
      intro m hm
      have hre := congr_arg Complex.re hm
      simp at hre
      linarith
    have hg : Continuous (fun y : ℝ => ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1) := by fun_prop
    exact hdiff.continuousAt.comp_of_eq hg.continuousAt rfl
  refine (integrable_exp_neg_abs.const_mul (Real.sqrt (2 * Real.pi))).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have heq : ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1 = (1 / 2 : ℂ) + (y : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq]
  exact norm_Gamma_half_add_mul_I y

private lemma mellin_inv_mul_exp {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t : ℝ => (t : ℂ) ^ (-1 : ℂ) • (Real.exp (-t) : ℂ)) s = Complex.Gamma (s - 1) := by
  rw [mellin_cpow_smul]
  have hsub : s + (-1 : ℂ) = s - 1 := (sub_eq_add_neg s 1).symm
  rw [hsub, ← Complex.GammaIntegral_eq_mellin, Complex.Gamma_eq_integral]
  simp [hs]

private lemma mellinInv_congr {σ x : ℝ} (hx : 0 < x) {f g : ℂ → ℂ}
    (h : ∀ y : ℝ, f ((σ : ℂ) + (y : ℂ) * Complex.I) = g ((σ : ℂ) + (y : ℂ) * Complex.I)) :
    mellinInv σ f x = mellinInv σ g x := by
  rw [mellinInv_eq_fourierInv σ f hx, mellinInv_eq_fourierInv σ g hx]
  have hfun : (fun y : ℝ => f ((σ : ℂ) + 2 * (Real.pi : ℂ) * (y : ℂ) * Complex.I)) =
      (fun y : ℝ => g ((σ : ℂ) + 2 * (Real.pi : ℂ) * (y : ℂ) * Complex.I)) := by
    funext y
    have h1 := h (2 * Real.pi * y)
    have harg : (σ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I =
        (σ : ℂ) + 2 * (Real.pi : ℂ) * (y : ℂ) * Complex.I := by
      push_cast; ring
    rwa [harg] at h1
  rw [hfun]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154533.main) := by
  intro hmain
  let φ : ℂ → ℂ := fun s => (s - 1)⁻¹
  have hφ_diff : DifferentiableOn ℂ φ {s : ℂ | (5 / 4 : ℝ) < s.re ∧ s.re < 2} := by
    intro s hs
    have hne : s - 1 ≠ 0 := by
      intro h0
      have hre := congr_arg Complex.re h0
      simp at hre
      linarith [hs.1]
    have hd : DifferentiableAt ℂ (fun z : ℂ => z - 1) s :=
      differentiableAt_id.sub (differentiableAt_const (1 : ℂ))
    exact (hd.inv hne).differentiableWithinAt
  have hφ_zero : DifferentiableAt ℂ φ 0 := by
    have hd : DifferentiableAt ℂ (fun z : ℂ => z - 1) (0 : ℂ) :=
      differentiableAt_id.sub (differentiableAt_const (1 : ℂ))
    exact hd.inv (by norm_num)
  have hφ_bound : ∀ s : ℂ, (5 / 4 : ℝ) < s.re → s.re < 2 →
      ‖φ s‖ ≤ 4 * Real.exp (0 * |s.im|) := by
    intro s hs1 _
    simp only [φ, zero_mul, Real.exp_zero, mul_one, norm_inv]
    have hre : (1 / 4 : ℝ) ≤ (s - 1).re := by simp; linarith
    have hnorm : (1 / 4 : ℝ) ≤ ‖s - 1‖ := hre.trans (Complex.re_le_norm (s - 1))
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have heq_vert : ∀ y : ℝ,
      Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        φ (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
      Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1) := by
    intro y
    set w : ℂ := ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1
    have hw : w ≠ 0 := by
      intro h0
      have hre := congr_arg Complex.re h0
      simp [w] at hre
      linarith
    have hadd : ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I = w + 1 := by simp [w]
    simp only [φ, hadd, add_sub_cancel_right]
    rw [Complex.Gamma_add_one w hw]
    field_simp
  have hVI : Complex.VerticalIntegrable (fun s => Complex.Gamma s * φ s) (3 / 2) := by
    show Integrable (fun y : ℝ =>
      Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        φ (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
    have h1 : Integrable (fun y : ℝ =>
        Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1)) :=
      verticalIntegrable_Gamma_sub_one
    simpa only [heq_vert] using h1
  have htend := hmain (5 / 4) 2 (3 / 2) 4 0 φ
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by positivity) hφ_diff hφ_zero hφ_bound hVI
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (-1 : ℂ) • (Real.exp (-t) : ℂ)
  have hmellin_eq : ∀ y : ℝ,
      mellin f (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
      Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        φ (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
    intro y
    rw [heq_vert y, mellin_inv_mul_exp]
    simp
    norm_num
  have hf_conv : MellinConvergent f ((3 / 2 : ℝ) : ℂ) := by
    show MellinConvergent (fun t : ℝ => (t : ℂ) ^ (-1 : ℂ) • (Real.exp (-t) : ℂ)) ((3 / 2 : ℝ) : ℂ)
    rw [MellinConvergent.cpow_smul]
    have hre : 0 < (((3 / 2 : ℝ) : ℂ) + (-1 : ℂ)).re := by simp; norm_num
    have hgc := Complex.GammaIntegral_convergent hre
    refine hgc.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp [mul_comm]
  have hVI_f : Complex.VerticalIntegrable (mellin f) (3 / 2) := by
    show Integrable (fun y : ℝ => mellin f (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
    have h1 : Integrable (fun y : ℝ =>
        Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          φ (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := hVI
    simpa only [hmellin_eq] using h1
  have hmellinInv_eval : ∀ x : ℝ, 0 < x →
      mellinInv (3 / 2) (fun s => Complex.Gamma s * φ s) x = f x := by
    intro x hx
    rw [mellinInv_congr hx (fun y => (hmellin_eq y).symm)]
    apply mellinInv_mellin_eq (3 / 2) f hx hf_conv hVI_f
    have hcont_cpow : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-1 : ℂ)) x := by
      refine Complex.continuous_ofReal.continuousAt.cpow continuousAt_const ?_
      left; simp [hx]
    exact hcont_cpow.smul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousAt
  have hφ0 : φ 0 = -1 := by simp [φ]
  rw [hφ0] at htend
  have hnorm_tend : Tendsto (fun x : ℝ => ‖mellinInv (3 / 2) (fun s => Complex.Gamma s * φ s) x‖)
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    simpa using htend.norm
  have hlt2 : ∀ᶠ x : ℝ in nhdsWithin 0 (Ioi 0),
      ‖mellinInv (3 / 2) (fun s => Complex.Gamma s * φ s) x‖ < 2 :=
    hnorm_tend.eventually (gt_mem_nhds (by norm_num))
  have hmem : ∀ᶠ x : ℝ in nhdsWithin 0 (Ioi 0), x ∈ Ioo (0 : ℝ) (1 / 8) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  obtain ⟨x, hxlt, hx0, hx8⟩ := (hlt2.and hmem).exists
  rw [hmellinInv_eval x hx0] at hxlt
  have hfx_norm : ‖f x‖ = x⁻¹ * Real.exp (-x) := by
    simp only [f, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp [Real.rpow_neg_one]
  rw [hfx_norm] at hxlt
  have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-x) := by
    have h1 := Real.add_one_le_exp (-x)
    linarith
  have hinv_gt : (8 : ℝ) < x⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hx0]
    linarith
  nlinarith
