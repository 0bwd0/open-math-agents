import OMAStatements.S_mo_349191
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_349191.main := by
  intro η hη n
  unfold OMA.S_mo_349191.gaussianMoment OMA.S_mo_349191.upperGamma
  set s : ℝ := (n : ℝ) + 1 / 2 with hs_def
  have hs : 0 < s := by positivity
  set z : ℝ := η ^ 2 / 2 with hz_def
  have hz : 0 < z := by positivity
  set F : ℝ → ℝ := fun t => Real.exp (-t) * t ^ (s - 1) with hF_def
  set f : ℝ → ℝ := fun x => Real.exp (-(x ^ 2) / 2) * x ^ (2 * n) with hf_def
  -- Step A: lower incomplete gamma as an integral over `Ioc 0 z`.
  have hint : IntegrableOn F (Ioi 0) := Real.GammaIntegral_convergent hs
  have hA : Real.Gamma s - ∫ t in Ioi z, F t = ∫ t in Ioc 0 z, F t := by
    rw [Real.Gamma_eq_integral hs]
    have hdisj : Disjoint (Ioc 0 z) (Ioi z) :=
      Set.disjoint_left.2 fun x hx hx' => (not_lt.2 hx.2) hx'
    have hU : Ioc 0 z ∪ Ioi z = Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hz.le
    have := setIntegral_union hdisj measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hz.le))
    rw [hU] at this
    change (∫ t in Ioi 0, F t) - _ = _
    rw [this]
    ring
  -- Step B: change of variables `t = x^2/2`.
  have himg : (fun x : ℝ => x ^ 2 / 2) '' Ioc 0 η = Ioc 0 z := by
    ext t
    constructor
    · rintro ⟨x, ⟨hx0, hxη⟩, rfl⟩
      refine ⟨by positivity, ?_⟩
      rw [hz_def]
      have : x ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hx0.le hxη 2
      linarith
    · rintro ⟨ht0, htz⟩
      refine ⟨Real.sqrt (2 * t), ⟨Real.sqrt_pos.2 (by linarith), ?_⟩, ?_⟩
      · rw [Real.sqrt_le_left]
        · rw [hz_def] at htz; linarith
        · exact hη.le
      · show Real.sqrt (2 * t) ^ 2 / 2 = t
        rw [Real.sq_sqrt (by linarith)]
        ring
  have hderiv : ∀ x ∈ Ioc (0 : ℝ) η,
      HasDerivWithinAt (fun x : ℝ => x ^ 2 / 2) x (Ioc 0 η) x := by
    intro x _
    have := (hasDerivAt_pow 2 x).div_const 2
    have h : ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 = x := by norm_num
    rw [h] at this
    exact this.hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ => x ^ 2 / 2) (Ioc 0 η) := by
    intro x hx y hy h
    have h2 : x ^ 2 = y ^ 2 := by simp only at h; linarith
    exact (pow_left_inj₀ hx.1.le hy.1.le two_ne_zero).1 h2
  have hB : ∫ t in Ioc 0 z, F t = ∫ x in Ioc 0 η, |x| • F (x ^ 2 / 2) := by
    rw [← himg]
    exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hderiv hinj F
  -- Step C: pointwise simplification.
  have hC : ∫ x in Ioc 0 η, |x| • F (x ^ 2 / 2) =
      (∫ x in Ioc 0 η, f x) / (2 : ℝ) ^ (s - 1) := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hx0 : 0 < x := hx.1
    simp only [hF_def, hf_def, smul_eq_mul]
    rw [abs_of_pos hx0, Real.div_rpow (sq_nonneg x) (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast_mul hx0.le 2 (s - 1)]
    have e1 : x * x ^ ((2 : ℕ) * (s - 1)) = x ^ (2 * n) := by
      rw [← Real.rpow_natCast x (2 * n),
        show (((2 * n : ℕ) : ℝ)) = 1 + (2 : ℕ) * (s - 1) by rw [hs_def]; push_cast; ring,
        Real.rpow_add hx0, Real.rpow_one]
    rw [neg_div, ← e1]
    ring
  -- Step D: evenness.
  have hcont : Continuous f := by
    rw [hf_def]
    fun_prop
  have hD : ∫ x in -η..η, f x = 2 * ∫ x in Ioc 0 η, f x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hneg := intervalIntegral.integral_comp_neg (a := 0) (b := η) f
    rw [neg_zero] at hneg
    have hfe : ∀ x, f (-x) = f x := by
      intro x
      simp only [hf_def]
      rw [neg_sq, Even.neg_pow ⟨n, two_mul n⟩]
    simp only [hfe] at hneg
    rw [← hneg, intervalIntegral.integral_of_le hη.le]
    ring
  -- Assemble.
  change (1 / η ^ (2 * n)) * (1 / Real.sqrt (2 * Real.pi)) * (∫ x in -η..η, f x) = _
  rw [hD, hA, hB, hC]
  set I := ∫ x in Ioc 0 η, f x
  have h2s : (2 : ℝ) ^ (s - 1) = 2 ^ n / Real.sqrt 2 := by
    rw [hs_def, show (n : ℝ) + 1 / 2 - 1 = (n : ℝ) - 1 / 2 by ring,
      Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  rw [h2s, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hpp : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hη2 : (0 : ℝ) < η ^ (2 * n) := by positivity
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  field_simp
  linear_combination (-I) * hsq2
