import OMAStatements.S_mo_300299
import Mathlib

open OMA.S_mo_300299
open MeasureTheory Filter

private lemma exp_add_one_ne_zero (s : ℝ) :
    Complex.exp (s : ℂ) - (-1 : ℂ) ≠ 0 := by
  have h1 : Complex.exp (s : ℂ) - (-1 : ℂ) = ((Real.exp s + 1 : ℝ) : ℂ) := by
    rw [sub_neg_eq_add, ← Complex.ofReal_exp]
    push_cast
    rfl
  rw [h1]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

private lemma norm_exp_add_one (s : ℝ) :
    ‖Complex.exp (s : ℂ) - (-1 : ℂ)‖ = Real.exp s + 1 := by
  have h1 : Complex.exp (s : ℂ) - (-1 : ℂ) = ((Real.exp s + 1 : ℝ) : ℂ) := by
    rw [sub_neg_eq_add, ← Complex.ofReal_exp]
    push_cast
    rfl
  rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma norm_exp_I_mul_mul (t s : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (s : ℂ))‖ = 1 := by
  have h : Complex.I * (t : ℂ) * (s : ℂ) = Complex.I * ((t * s : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.norm_exp_I_mul_ofReal]

private lemma integral_exp_I_mul (t R : ℝ) (ht : 0 < t) :
    (∫ (s : ℝ) in (-(R + Real.pi / t))..(-R),
      Complex.exp (Complex.I * (t : ℂ) * (s : ℂ))) =
    (2 * Complex.exp (Complex.I * (t : ℂ) * ((-R : ℝ) : ℂ))) / (Complex.I * (t : ℂ)) := by
  have hIt : Complex.I * (t : ℂ) ≠ 0 := by
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')
  let E : ℝ → ℂ := fun s =>
    Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)) / (Complex.I * (t : ℂ))
  have hderiv : ∀ s ∈ Set.uIcc (-(R + Real.pi / t)) (-R),
      HasDerivAt E (Complex.exp (Complex.I * (t : ℂ) * (s : ℂ))) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => Complex.I * (t : ℂ) * (x : ℂ)) (Complex.I * (t : ℂ)) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Complex.I * (t : ℂ))
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))
        (Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)) * (Complex.I * (t : ℂ))) s :=
      h1.cexp
    have h3 := h2.div_const (Complex.I * (t : ℂ))
    simpa [E, mul_div_cancel_right₀ _ hIt] using h3
  have hint : IntervalIntegrable (fun s : ℝ => Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)))
      volume (-(R + Real.pi / t)) (-R) := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hexp :
      Complex.exp (Complex.I * (t : ℂ) * ((-(R + Real.pi / t) : ℝ) : ℂ)) =
        -Complex.exp (Complex.I * (t : ℂ) * ((-R : ℝ) : ℂ)) := by
    have harg :
        Complex.I * (t : ℂ) * ((-(R + Real.pi / t) : ℝ) : ℂ) =
          Complex.I * (t : ℂ) * ((-R : ℝ) : ℂ) + -(Real.pi * Complex.I) := by
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      push_cast
      field_simp [htC]
      ring
    rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  simp only [E, hexp]
  ring

private lemma not_tendsto_inner (t : ℝ) (ht : 0 < t) (L : ℂ) :
    ¬ Tendsto
      (fun R : ℝ =>
        ∫ (s : ℝ) in (-R)..R,
          Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)) /
            (Complex.exp (s : ℂ) - (-1 : ℂ)))
      atTop (nhds L) := by
  intro hF
  set h : ℝ := Real.pi / t
  have hh_pos : 0 < h := div_pos Real.pi_pos ht
  let g : ℝ → ℂ := fun s =>
    Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)) / (Complex.exp (s : ℂ) - (-1 : ℂ))
  let e : ℝ → ℂ := fun s => Complex.exp (Complex.I * (t : ℂ) * (s : ℂ))
  let r : ℝ → ℂ := fun s =>
    (Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)) * Complex.exp (s : ℂ)) /
      (Complex.exp (s : ℂ) - (-1 : ℂ))
  let F : ℝ → ℂ := fun R => ∫ (s : ℝ) in (-R)..R, g s
  have hg_cont : Continuous g := by
    apply Continuous.div
    · fun_prop
    · fun_prop
    · exact exp_add_one_ne_zero
  have hr_cont : Continuous r := by
    apply Continuous.div
    · fun_prop
    · fun_prop
    · exact exp_add_one_ne_zero
  have he_cont : Continuous e := by fun_prop
  have hdiff_tendsto : Tendsto (fun R : ℝ => ‖F (R + h) - F R‖) atTop (nhds 0) := by
    have hshift : Tendsto (fun R : ℝ => F (R + h)) atTop (nhds L) :=
      hF.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have hsub : Tendsto (fun R : ℝ => F (R + h) - F R) atTop (nhds (L - L)) :=
      hshift.sub hF
    rw [sub_self] at hsub
    simpa using hsub.norm
  have hlower : ∀ R : ℝ, 0 ≤ R →
      2 / t - 2 * Real.exp (-R) * h ≤ ‖F (R + h) - F R‖ := by
    intro R hR
    have hsplit1 :
        (∫ s in (-(R + h))..(-R), g s) + (∫ s in (-R)..R, g s) =
          ∫ s in (-(R + h))..R, g s :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
    have hsplit2 :
        (∫ s in (-(R + h))..R, g s) + (∫ s in R..(R + h), g s) =
          ∫ s in (-(R + h))..(R + h), g s :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
    have hFsub :
        F (R + h) - F R =
          (∫ s in (-(R + h))..(-R), g s) + (∫ s in R..(R + h), g s) := by
      change (∫ s in (-(R + h))..(R + h), g s) - (∫ s in (-R)..R, g s) = _
      rw [← hsplit2, ← hsplit1]
      ring
    have hgsub : ∀ s : ℝ, g s = e s - r s := by
      intro s
      have hne := exp_add_one_ne_zero s
      dsimp only [g, e, r]
      field_simp [hne]
      ring
    have hleft_eq :
        (∫ s in (-(R + h))..(-R), g s) =
          (∫ s in (-(R + h))..(-R), e s) - (∫ s in (-(R + h))..(-R), r s) := by
      have : (∫ s in (-(R + h))..(-R), g s) =
          ∫ s in (-(R + h))..(-R), (e s - r s) := by
        congr 1
        ext s
        exact hgsub s
      rw [this, intervalIntegral.integral_sub
        (he_cont.intervalIntegrable _ _) (hr_cont.intervalIntegrable _ _)]
    have hright_bound : ‖∫ s in R..(R + h), g s‖ ≤ Real.exp (-R) * h := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := R) (b := R + h)
        (f := g) (C := Real.exp (-R)) (by
          intro s hs
          rw [Set.uIoc_of_le (by linarith)] at hs
          dsimp only [g]
          rw [norm_div, norm_exp_I_mul_mul, norm_exp_add_one, Real.exp_neg]
          have hs' : Real.exp R ≤ Real.exp s + 1 := by
            have := Real.exp_le_exp.mpr hs.1.le
            linarith
          simpa [one_div] using one_div_le_one_div_of_le (Real.exp_pos R) hs')
      simpa [abs_of_pos hh_pos] using h1
    have herr_bound : ‖∫ s in (-(R + h))..(-R), r s‖ ≤ Real.exp (-R) * h := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(R + h)) (b := -R)
        (f := r) (C := Real.exp (-R)) (by
          intro s hs
          rw [Set.uIoc_of_le (by linarith)] at hs
          dsimp only [r]
          rw [norm_div, norm_mul, norm_exp_I_mul_mul, one_mul, Complex.norm_exp_ofReal,
            norm_exp_add_one]
          have hden : 1 ≤ Real.exp s + 1 := by linarith [Real.exp_pos s]
          have hdiv : Real.exp s / (Real.exp s + 1) ≤ Real.exp s :=
            div_le_self (Real.exp_pos s).le hden
          exact hdiv.trans (Real.exp_le_exp.mpr hs.2))
      have habs : |-R - -(R + h)| = h := by
        have : -R - -(R + h) = h := by ring
        rw [this, abs_of_pos hh_pos]
      rw [habs] at h1
      exact h1
    have hmain_norm : ‖∫ s in (-(R + h))..(-R), e s‖ = 2 / t := by
      dsimp only [e]
      rw [integral_exp_I_mul t R ht, norm_div, norm_mul, Complex.norm_ofNat,
        norm_exp_I_mul_mul, mul_one, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg ht.le]
    have htri :
        ‖∫ s in (-(R + h))..(-R), e s‖ ≤
          ‖F (R + h) - F R‖ + ‖∫ s in (-(R + h))..(-R), r s‖ +
            ‖∫ s in R..(R + h), g s‖ := by
      have heq :
          (∫ s in (-(R + h))..(-R), e s) =
            (F (R + h) - F R) + (∫ s in (-(R + h))..(-R), r s) -
              (∫ s in R..(R + h), g s) := by
        rw [hFsub, hleft_eq]
        ring
      rw [heq]
      calc ‖(F (R + h) - F R) + (∫ s in (-(R + h))..(-R), r s) -
              (∫ s in R..(R + h), g s)‖
          ≤ ‖(F (R + h) - F R) + (∫ s in (-(R + h))..(-R), r s)‖ +
              ‖∫ s in R..(R + h), g s‖ := norm_sub_le _ _
        _ ≤ ‖F (R + h) - F R‖ + ‖∫ s in (-(R + h))..(-R), r s‖ +
              ‖∫ s in R..(R + h), g s‖ := by
            gcongr
            exact norm_add_le _ _
    linarith
  have hlim_lower :
      Tendsto (fun R : ℝ => 2 / t - 2 * Real.exp (-R) * h) atTop (nhds (2 / t)) := by
    have hexp0 : Tendsto (fun R : ℝ => Real.exp (-R)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun R : ℝ => 2 * Real.exp (-R) * h) atTop (nhds (2 * 0 * h)) :=
      (hexp0.const_mul 2).mul_const h
    simpa using tendsto_const_nhds.sub h2
  have hle : 2 / t ≤ 0 :=
    le_of_tendsto_of_tendsto hlim_lower hdiff_tendsto
      (eventually_atTop.mpr ⟨0, hlower⟩)
  have hpos : 0 < 2 / t := div_pos (by norm_num) ht
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300299.main) := by
  intro hmain
  obtain ⟨C', _, hlam⟩ :=
    hmain 1 2 (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three])
  have hnotmem : (-1 : ℂ) ∉ sector 2 := by
    simp only [sector, Set.mem_ofPred_eq, Complex.arg_neg_one,
      abs_of_pos Real.pi_pos, not_lt]
    linarith [Real.pi_gt_three]
  obtain ⟨f, h_ae, _, _⟩ := hlam (-1) hnotmem
  have : (ae (volume.restrict (Set.Ioi (0 : ℝ)))).NeBot :=
    ae_restrict_neBot.mpr (by simp [Real.volume_Ioi])
  have h_ev := (ae_restrict_mem measurableSet_Ioi).and h_ae
  obtain ⟨t, ht_pos, ht_tendsto⟩ := h_ev.exists
  exact not_tendsto_inner t ht_pos (f t) ht_tendsto
