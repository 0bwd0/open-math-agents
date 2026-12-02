import OMAStatements.S_mo_356870
import Mathlib

namespace OMA.W263

open MeasureTheory Filter

theorem key (d : ℕ) (hd : 1 ≤ d) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (hsupp : ∀ᵐ x ∂μ, ‖x‖ ≤ 1) :
    ∃ ω : EuclideanSpace ℝ (Fin d), ‖ω‖ = Real.sqrt d ∧ 1 / 2 ≤ ‖charFun μ ω‖ := by
  have hint : ∀ j : Fin d, Integrable (fun x : EuclideanSpace ℝ (Fin d) => (x j) ^ 2) μ := by
    intro j
    refine Integrable.of_bound (C := 1) ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · filter_upwards [hsupp] with x hx
      have h1 : (x j) ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (f := fun i => (x i) ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ j)
      have h2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      linarith
  have hsum : ∑ j, ∫ x, (x j) ^ 2 ∂μ ≤ ∑ _j : Fin d, (1 / (d : ℝ)) := by
    rw [← integral_finsetSum _ (fun j _ => hint j)]
    have : ∫ x, ∑ j, (x j) ^ 2 ∂μ ≤ ∫ _x, (1:ℝ) ∂μ := by
      refine integral_mono_ae (integrable_finsetSum _ (fun j _ => hint j)) (integrable_const _) ?_
      filter_upwards [hsupp] with x hx
      rw [← EuclideanSpace.real_norm_sq_eq]
      nlinarith [norm_nonneg x]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    rw [mul_one_div_cancel hd']
    exact this
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  refine ⟨EuclideanSpace.single j (Real.sqrt d), ?_, ?_⟩
  · rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  · have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) =>
        Complex.exp ((inner ℝ x (EuclideanSpace.single j (Real.sqrt d)) : ℝ) * Complex.I) := by
      fun_prop
    have hI : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        Complex.exp ((inner ℝ x (EuclideanSpace.single j (Real.sqrt d)) : ℝ) * Complex.I)) μ := by
      refine Integrable.of_bound (C := 1) hcont.aestronglyMeasurable ?_
      filter_upwards with x
      rw [Complex.norm_exp_ofReal_mul_I]
    have hre : (charFun μ (EuclideanSpace.single j (Real.sqrt d))).re =
        ∫ x, Real.cos (Real.sqrt d * x j) ∂μ := by
      rw [charFun_apply]
      have := integral_re hI
      simp only [RCLike.re_to_complex] at this
      rw [← this]
      congr 1
      ext x
      rw [Complex.exp_ofReal_mul_I_re, EuclideanSpace.inner_single_right]
      simp
    have hlow : ∫ x, (1 - (Real.sqrt d * x j) ^ 2 / 2) ∂μ ≤ ∫ x, Real.cos (Real.sqrt d * x j) ∂μ := by
      refine integral_mono ?_ ?_ (fun x => Real.one_sub_sq_div_two_le_cos)
      · exact (integrable_const _).sub (((hint j).const_mul (Real.sqrt d ^ 2)).div_const 2 |>.congr
          (Eventually.of_forall fun x => by simp only; ring))
      · refine Integrable.of_bound (C := 1) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
        filter_upwards with x
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
    have hcomp : ∫ x, (1 - (Real.sqrt d * x j) ^ 2 / 2) ∂μ = 1 - (d / 2) * ∫ x, (x j) ^ 2 ∂μ := by
      have h1 : (fun x : EuclideanSpace ℝ (Fin d) => 1 - (Real.sqrt d * x j) ^ 2 / 2) =
          fun x => (1:ℝ) - ((d:ℝ) / 2) * (x j) ^ 2 := by
        ext x
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        ring
      rw [h1, integral_sub (integrable_const _) ((hint j).const_mul _), integral_const_mul]
      simp
    have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have h3 : (d / 2 : ℝ) * ∫ x, (x j) ^ 2 ∂μ ≤ 1 / 2 := by
      calc (d / 2 : ℝ) * ∫ x, (x j) ^ 2 ∂μ ≤ (d / 2) * (1 / d) :=
            mul_le_mul_of_nonneg_left hj (by positivity)
        _ = 1 / 2 := by field_simp
    calc (1 / 2 : ℝ) ≤ (charFun μ (EuclideanSpace.single j (Real.sqrt d))).re := by
          rw [hre]; linarith
      _ ≤ ‖charFun μ (EuclideanSpace.single j (Real.sqrt d))‖ := Complex.re_le_norm _

theorem half_ev (D : ℕ) (μ : (d : ℕ) → Measure (EuclideanSpace ℝ (Fin d))) (r : ℕ → ℝ)
    (b : ℝ → ℝ) (hU : OMA.S_mo_356870.UnitBallProbabilities D μ)
    (hB : OMA.S_mo_356870.DecayBound D μ r b)
    (hr : ∀ᶠ d : ℕ in atTop, r d ≤ Real.sqrt d) :
    ∀ᶠ d : ℕ in atTop, 1 / 2 ≤ b (Real.sqrt d) := by
  filter_upwards [hr, eventually_ge_atTop (max D 1)] with d hrd hd
  obtain ⟨hP, hs⟩ := hU d (le_of_max_le_left hd)
  obtain ⟨ω, hω, hc⟩ := key d (le_of_max_le_right hd) (μ d) hs
  have := hB d (le_of_max_le_left hd) ω (hω ▸ hrd)
  rw [hω] at this
  linarith

theorem no_tend (g : ℕ → ℝ) (h1 : ∀ᶠ d : ℕ in atTop, 1 / 2 ≤ g d)
    (h2 : Tendsto g atTop (nhds 0)) : False := by
  have h3 := (tendsto_order.1 h2).2 (1 / 2) (by norm_num)
  obtain ⟨d, ha, hb⟩ := (h1.and h3).exists
  linarith

theorem sqrt_tend : Tendsto (fun d : ℕ => Real.sqrt d) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem stretch_tend (C : ℝ) :
    Tendsto (fun d : ℕ => OMA.S_mo_356870.StretchedExponential C (Real.sqrt d)) atTop (nhds 0) := by
  have h := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 99 / 100)).comp sqrt_tend)).const_mul C)
  simpa [OMA.S_mo_356870.StretchedExponential, Function.comp_def] using h

end OMA.W263

open MeasureTheory Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356870.main) := by
  rintro (⟨D, μ, C, hC, hU, hB⟩ | ⟨D, μ, C, K, hC, hK, hU, hB⟩ | ⟨D, μ, R, hU, hR, hRe, hk⟩)
  · exact OMA.W263.no_tend _ (OMA.W263.half_ev D μ _ _ hU hB
      (Eventually.of_forall fun d => Real.sqrt_nonneg _)) (OMA.W263.stretch_tend C)
  · refine OMA.W263.no_tend _ (OMA.W263.half_ev D μ _ _ hU hB ?_) (OMA.W263.stretch_tend C)
    have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).bound
      (inv_pos.2 hK)
    have hlo' := tendsto_natCast_atTop_atTop.eventually (hlo.and (eventually_ge_atTop (1:ℝ)))
    filter_upwards [hlo'] with d hd
    obtain ⟨h1, h2⟩ := hd
    have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg h2
    have hpow : 0 ≤ (d : ℝ) ^ (1 / 2 : ℝ) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_nonneg hpow] at h1
    rw [Real.sqrt_eq_rpow]
    have := mul_le_mul_of_nonneg_left h1 hK.le
    rwa [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul] at this
  · obtain ⟨C, hC, hB⟩ := hk 1 one_pos
    refine OMA.W263.no_tend _ (OMA.W263.half_ev D μ _ _ hU hB ?_) ?_
    · filter_upwards [hRe (1 / 2) (by norm_num)] with d hd
      rwa [Real.sqrt_eq_rpow]
    · simpa using (tendsto_const_nhds (x := C)).div_atTop OMA.W263.sqrt_tend
