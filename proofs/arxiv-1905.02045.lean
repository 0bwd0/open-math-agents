import OMAStatements.S_arxiv_1905_02045
import Mathlib

open MeasureTheory Filter Topology

private lemma slitPlane_one_sub_inv_mul_exp {ω : ℂ} (hω : ∀ x : ℝ, x ≤ 1 → ω ≠ (x : ℂ))
    {t : ℝ} (ht : 0 ≤ t) :
    (1 - ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ)) ∈ Complex.slitPlane := by
  have hω0 : ω ≠ 0 := by simpa using hω 0 (by norm_num)
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  have hre : (1 - ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ)).re ≤ 0 := hnot.1
  have him : (1 - ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ)).im = 0 := hnot.2
  set r : ℝ := Real.exp (-2 * Real.pi * t)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  set y : ℝ := (1 - ω⁻¹ * (r : ℂ)).re
  have hy_le0 : y ≤ 0 := hre
  have hreal : (1 - ω⁻¹ * (r : ℂ)) = (y : ℂ) := by
    apply Complex.ext
    · simp [y]
    · simp [him]
  have h1y_pos : 0 < 1 - y := by linarith
  have hinv : ω⁻¹ * (r : ℂ) = (1 - (y : ℂ)) := by linear_combination -hreal
  have hω_eq : ω = ((r / (1 - y) : ℝ) : ℂ) := by
    have h1y_ne : ((1 - y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1y_pos.ne'
    rw [Complex.ofReal_div, eq_div_iff h1y_ne, Complex.ofReal_sub, Complex.ofReal_one]
    calc ω * (1 - (y : ℂ)) = ω * (ω⁻¹ * (r : ℂ)) := by rw [← hinv]
      _ = (r : ℂ) := by rw [← mul_assoc, mul_inv_cancel₀ hω0, one_mul]
  have hle1 : r / (1 - y) ≤ 1 := by
    rw [div_le_one h1y_pos]
    linarith
  exact hω (r / (1 - y)) hle1 hω_eq

private lemma denom_ne_zero {ω : ℂ} (hω : ∀ x : ℝ, x ≤ 1 → ω ≠ (x : ℂ))
    {t : ℝ} (ht : 0 ≤ t) :
    ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1 ≠ 0 := by
  intro h0
  have heq : ω * (Real.exp (2 * Real.pi * t) : ℂ) = 1 := sub_eq_zero.mp h0
  have hexp_ge1 : 1 ≤ Real.exp (2 * Real.pi * t) :=
    Real.one_le_exp (by nlinarith [Real.pi_pos])
  have hω_eq : ω = (((Real.exp (2 * Real.pi * t))⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv]
    exact eq_inv_of_mul_eq_one_left heq
  exact hω (Real.exp (2 * Real.pi * t))⁻¹ (inv_le_one_of_one_le₀ hexp_ge1) hω_eq

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_02045.main := by
  intro ω hω
  have hω0 : ω ≠ 0 := by simpa using hω 0 (by norm_num)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let F : ℝ → ℂ := fun t =>
    (1 / (2 * (Real.pi : ℂ))) * Complex.log (1 - ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ))
  let f : ℝ → ℂ := fun t => 1 / (ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (f t) t := by
    intro t ht
    have hslit : (1 - ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ)) ∈ Complex.slitPlane :=
      slitPlane_one_sub_inv_mul_exp hω ht
    have h1 : HasDerivAt (fun s : ℝ => (-2 * Real.pi) * s) (-2 * Real.pi) t :=
      ((hasDerivAt_id t).const_mul (-2 * Real.pi)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-2 * Real.pi * s))
        (Real.exp (-2 * Real.pi * t) * (-2 * Real.pi)) t := by
      have h2' := h1.exp
      simpa only [mul_assoc] using h2'
    have h3 : HasDerivAt (fun s : ℝ => (Real.exp (-2 * Real.pi * s) : ℂ))
        ((Real.exp (-2 * Real.pi * t) * (-2 * Real.pi) : ℝ) : ℂ) t :=
      h2.ofReal_comp
    have h4 : HasDerivAt (fun s : ℝ => 1 - ω⁻¹ * (Real.exp (-2 * Real.pi * s) : ℂ))
        (0 - ω⁻¹ * ((Real.exp (-2 * Real.pi * t) * (-2 * Real.pi) : ℝ) : ℂ)) t :=
      (hasDerivAt_const t (1 : ℂ)).sub (h3.const_mul ω⁻¹)
    have h5 : HasDerivAt (fun s : ℝ => Complex.log (1 - ω⁻¹ * (Real.exp (-2 * Real.pi * s) : ℂ)))
        ((0 - ω⁻¹ * ((Real.exp (-2 * Real.pi * t) * (-2 * Real.pi) : ℝ) : ℂ)) •
          (1 - ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ))⁻¹) t :=
      HasDerivAt.scomp t (Complex.hasDerivAt_log hslit) h4
    refine (h5.const_mul (1 / (2 * (Real.pi : ℂ)))).congr_deriv ?_
    have hden1 : 1 - ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ) ≠ 0 :=
      Complex.slitPlane_ne_zero hslit
    have hden2 : ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1 ≠ 0 := denom_ne_zero hω ht
    have hexp_mul : (Real.exp (2 * Real.pi * t) : ℂ) * (Real.exp (-2 * Real.pi * t) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      have : 2 * Real.pi * t + -2 * Real.pi * t = 0 := by ring
      rw [this, Real.exp_zero, Complex.ofReal_one]
    simp only [f, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    field_simp [hpi_ne, hden1, hden2, hω0]
    linear_combination -ω * hexp_mul
  have htend_exp : Tendsto (fun t : ℝ => Real.exp (-2 * Real.pi * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (-2 * Real.pi) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]) tendsto_id
    exact Real.tendsto_exp_atBot.comp h1
  have htend_expC : Tendsto (fun t : ℝ => (Real.exp (-2 * Real.pi * t) : ℂ)) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp htend_exp
    rw [Complex.ofReal_zero] at h
    exact h
  have htend_F : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 1 - ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ)) atTop (𝓝 1) := by
      have h := tendsto_const_nhds.sub (htend_expC.const_mul ω⁻¹)
      simpa only [mul_zero, sub_zero] using h
    have hlog_cont : ContinuousAt Complex.log 1 :=
      (Complex.hasDerivAt_log (by simp [Complex.mem_slitPlane_iff])).continuousAt
    have h2 : Tendsto (fun t : ℝ => Complex.log (1 - ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ)))
        atTop (𝓝 (Complex.log 1)) :=
      hlog_cont.tendsto.comp h1
    rw [Complex.log_one] at h2
    have h3 := h2.const_mul (1 / (2 * (Real.pi : ℂ)))
    simpa only [mul_zero] using h3
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    have hcont : ContinuousOn f (Set.Ici 0) := by
      intro t ht
      refine ContinuousAt.continuousWithinAt ?_
      have hc : Continuous (fun s : ℝ => ω * (Real.exp (2 * Real.pi * s) : ℂ) - 1) := by
        fun_prop
      exact continuousAt_const.div hc.continuousAt (denom_ne_zero hω ht)
    have hlim_g : Tendsto (fun t : ℝ => ‖1 / (ω - (Real.exp (-2 * Real.pi * t) : ℂ))‖)
        atTop (𝓝 ‖1 / ω‖) := by
      have hsub : Tendsto (fun t : ℝ => ω - (Real.exp (-2 * Real.pi * t) : ℂ)) atTop (𝓝 ω) := by
        have h := tendsto_const_nhds.sub htend_expC
        simpa only [sub_zero] using h
      exact (tendsto_const_nhds.div hsub hω0).norm
    have hne_g : ∀ t ∈ Set.Ici (0 : ℝ), ω - (Real.exp (-2 * Real.pi * t) : ℂ) ≠ 0 := by
      intro t ht h0
      have heq : ω = (Real.exp (-2 * Real.pi * t) : ℂ) := sub_eq_zero.mp h0
      have hle1 : Real.exp (-2 * Real.pi * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, ht.out])
      exact hω (Real.exp (-2 * Real.pi * t)) hle1 heq
    have hcont_g : ContinuousOn (fun t : ℝ => ‖1 / (ω - (Real.exp (-2 * Real.pi * t) : ℂ))‖)
        (Set.Ici 0) := by
      intro t ht
      have hc : Continuous (fun s : ℝ => ω - (Real.exp (-2 * Real.pi * s) : ℂ)) := by fun_prop
      exact (continuousAt_const.div hc.continuousAt (hne_g t ht)).norm.continuousWithinAt
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hlim_g) 1 one_pos
    let T' : ℝ := max T 0
    have hcomp : IsCompact (Set.Icc 0 T') := isCompact_Icc
    obtain ⟨M1, hM1⟩ := hcomp.exists_bound_of_continuousOn
      (hcont_g.mono (Set.Icc_subset_Ici_self))
    let M : ℝ := max M1 (‖1 / ω‖ + 1)
    have hbound : ∀ t ∈ Set.Ioi (0 : ℝ), ‖f t‖ ≤ M * Real.exp (-2 * Real.pi * t) := by
      intro t ht
      have hrewrite : f t = (Real.exp (-2 * Real.pi * t) : ℂ) *
          (1 / (ω - (Real.exp (-2 * Real.pi * t) : ℂ))) := by
        have hden1 := denom_ne_zero hω ht.out.le
        have hden2 := hne_g t ht.out.le
        have hexp_mul : (Real.exp (2 * Real.pi * t) : ℂ) * (Real.exp (-2 * Real.pi * t) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Real.exp_add]
          have : 2 * Real.pi * t + -2 * Real.pi * t = 0 := by ring
          rw [this, Real.exp_zero, Complex.ofReal_one]
        dsimp only [f]
        rw [one_div, one_div, eq_mul_inv_iff_mul_eq₀ hden2, inv_mul_eq_iff_eq_mul₀ hden1]
        linear_combination (ω - (Real.exp (-2 * Real.pi * t) : ℂ)) * 0 -
          (Real.exp (-2 * Real.pi * t) : ℂ) * 0 + ω * (hexp_mul.symm)
      rw [hrewrite, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      by_cases hle : t ≤ T'
      · have hle1 := hM1 t ⟨ht.out.le, hle⟩
        rw [Real.norm_of_nonneg (norm_nonneg _)] at hle1
        exact hle1.trans (le_max_left _ _)
      · have hge : T ≤ t := le_trans (le_max_left T 0) (le_of_not_ge hle)
        have hlt := hT t hge
        rw [Real.dist_eq] at hlt
        have hle2 : ‖1 / (ω - (Real.exp (-2 * Real.pi * t) : ℂ))‖ ≤ ‖1 / ω‖ + 1 := by
          linarith [(abs_lt.mp hlt).2]
        exact hle2.trans (le_max_right _ _)
    have hint_dom : IntegrableOn (fun t : ℝ => M * Real.exp (-2 * Real.pi * t)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by nlinarith [Real.pi_pos]) 0).const_mul M
    refine hint_dom.mono' (hcont.mono Set.Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hbound t ht
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf_int htend_F
  rw [hint]
  simp only [F, mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one, zero_sub]
  ring
