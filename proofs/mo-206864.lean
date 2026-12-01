import OMAStatements.S_mo_206864
import Mathlib

open OMA.S_mo_206864 MeasureTheory Metric

private lemma d12Norm_const_mul {N : ℕ} (c : ℝ) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : Differentiable ℝ u) :
    d12Norm (fun x => c * u x) = |c| * d12Norm u := by
  unfold d12Norm
  have hfd : ∀ x, ‖fderiv ℝ (fun y => c * u y) x‖ ^ 2 = c ^ 2 * ‖fderiv ℝ u x‖ ^ 2 := by
    intro x
    rw [fderiv_const_mul (hu x), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hfd, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma d12Norm_scale {N : ℕ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : Differentiable ℝ φ) {K r : ℝ} (hr : 0 < r)
    (hscale : (K * r⁻¹) ^ 2 * r ^ N = 1) :
    d12Norm (fun x => K * φ (r⁻¹ • x)) = d12Norm φ := by
  unfold d12Norm
  have hfd : ∀ x, ‖fderiv ℝ (fun y => K * φ (r⁻¹ • y)) x‖ ^ 2 =
      (K * r⁻¹) ^ 2 * ‖fderiv ℝ φ (r⁻¹ • x)‖ ^ 2 := by
    intro x
    have hd : DifferentiableAt ℝ (fun y => φ (r⁻¹ • y)) x :=
      (hφ (r⁻¹ • x)).comp x ((differentiableAt_id).const_smul r⁻¹)
    rw [fderiv_const_mul hd, fderiv_comp_smul r⁻¹, smul_smul, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
  simp_rw [hfd, integral_const_mul]
  rw [Measure.integral_comp_inv_smul volume (fun y => ‖fderiv ℝ φ y‖ ^ 2) r,
    finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (pow_pos hr N),
    ← mul_assoc, hscale, one_mul]

private lemma nemytskii_scale {N : ℕ} {p K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hscale : r ^ N * K ^ p = 1) (c : ℝ) (hc : 0 < c)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (hφ0 : ∀ y, 0 ≤ φ y) :
    nemytskii (fun _ t => |t| ^ p * Real.sin t) (fun x => (c * K) * φ (r⁻¹ • x)) =
      c ^ p * ∫ y, (φ y) ^ p * Real.sin ((c * K) * φ y) := by
  unfold nemytskii
  have heq : ∀ x, |c * K * φ (r⁻¹ • x)| ^ p * Real.sin (c * K * φ (r⁻¹ • x)) =
      (c ^ p * K ^ p) * ((φ (r⁻¹ • x)) ^ p * Real.sin (c * K * φ (r⁻¹ • x))) := by
    intro x
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hc.le hK.le) (hφ0 _)),
      Real.mul_rpow (mul_nonneg hc.le hK.le) (hφ0 _),
      Real.mul_rpow hc.le hK.le, mul_assoc]
  simp_rw [heq, integral_const_mul]
  rw [Measure.integral_comp_inv_smul volume (fun y => (φ y) ^ p * Real.sin (c * K * φ y)) r,
    finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (pow_pos hr N)]
  have hmul : c ^ p * K ^ p * r ^ N = c ^ p := by
    calc c ^ p * K ^ p * r ^ N = c ^ p * (r ^ N * K ^ p) := by ring
      _ = c ^ p * 1 := by rw [hscale]
      _ = c ^ p := mul_one _
  rw [← mul_assoc, hmul]

theorem OMA.solution : type_of% @OMA.S_mo_206864.main := by
  intro N hN
  let E := EuclideanSpace ℝ (Fin N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  let p : ℝ := (2 * (N : ℝ)) / ((N : ℝ) - 2)
  have hp : 0 < p := div_pos (by positivity) hN2_pos
  let F : E → ℝ → ℝ := fun _ t => |t| ^ p * Real.sin t
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro _
    exact (continuous_abs.rpow_const fun _ => Or.inr hp.le).mul Real.continuous_sin
  · intro _
    exact measurable_const
  · intro _ t
    dsimp only [F]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) p)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg t) p) (Real.abs_sin_le_one t)
  · let rOut : ℝ := (5 / 4 : ℝ) ^ ((N : ℝ)⁻¹)
    have hrOut_gt_one : 1 < rOut :=
      Real.one_lt_rpow (by norm_num) (inv_pos.mpr hN_pos)
    have hrOut_pos : 0 < rOut := lt_trans zero_lt_one hrOut_gt_one
    have hrOut_pow : rOut ^ N = 5 / 4 := by
      rw [← Real.rpow_natCast rOut N, ← Real.rpow_mul (by norm_num),
        inv_mul_cancel₀ hN_pos.ne', Real.rpow_one]
    let φ : ContDiffBump (0 : E) := ⟨1, rOut, zero_lt_one, hrOut_gt_one⟩
    have : Nontrivial E := by
      refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩⟩
      intro h
      have := congr_arg (fun v : E => v ⟨0, by omega⟩) h
      simp at this
    let V : ℝ := volume.real (ball (0 : E) 1)
    have hV_pos : 0 < V := by
      dsimp only [V]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne'
        measure_ball_lt_top.ne
    let A : Set E := ball (0 : E) rOut \ closedBall (0 : E) 1
    have hsub : closedBall (0 : E) 1 ⊆ ball (0 : E) rOut :=
      closedBall_subset_ball hrOut_gt_one
    have hvol_closed : volume.real (closedBall (0 : E) 1) = V := by
      rw [Measure.addHaar_real_closedBall_eq_addHaar_real_ball]
    have hvol_outer : volume.real (ball (0 : E) rOut) = (5 / 4 : ℝ) * V := by
      rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
        Measure.addHaar_real_closedBall volume (0 : E) hrOut_pos.le,
        finrank_euclideanSpace_fin, hrOut_pow]
    have hvol_A : volume.real A = (1 / 4 : ℝ) * V := by
      dsimp only [A]
      rw [measureReal_sdiff (μ := volume) hsub measurableSet_closedBall
        (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := rOut)).ne,
        hvol_outer, hvol_closed]
      ring
    have hA_lt_top : volume A < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top
    let Cφ : ℝ := d12Norm φ
    have hCφ_nonneg : 0 ≤ Cφ := Real.sqrt_nonneg _
    refine ⟨2 * Cφ + 1, by linarith, (1 / 2 : ℝ) * V, by positivity, ?_⟩
    intro δ hδ
    obtain ⟨m, hm⟩ := exists_nat_gt (Cφ / (4 * δ) + 1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : (0 : ℝ) ≤ Cφ / (4 * δ) := div_nonneg hCφ_nonneg (by positivity)
      linarith
    have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by
      have : (0 : ℝ) ≤ Cφ / (4 * δ) := div_nonneg hCφ_nonneg (by positivity)
      linarith
    let K : ℝ := 2 * Real.pi * (m : ℝ)
    have hK_pos : 0 < K := by positivity
    let c : ℝ := 1 + 1 / (4 * (m : ℝ))
    have hc_ge_one : 1 ≤ c := by
      dsimp only [c]
      have : (0 : ℝ) ≤ 1 / (4 * (m : ℝ)) := by positivity
      linarith
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc_ge_one
    have hc_le_two : c ≤ 2 := by
      dsimp only [c]
      have h4m : (1 : ℝ) ≤ 4 * (m : ℝ) := by linarith
      have : 1 / (4 * (m : ℝ)) ≤ 1 := div_le_one_of_le₀ h4m (by positivity)
      linarith
    let r : ℝ := K ^ (-(2 : ℝ) / ((N : ℝ) - 2))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hK_pos _
    have hscale_p : r ^ N * K ^ p = 1 := by
      dsimp only [r, p]
      rw [← Real.rpow_natCast (K ^ _), ← Real.rpow_mul hK_pos.le, ← Real.rpow_add hK_pos]
      have hexp : -(2 : ℝ) / ((N : ℝ) - 2) * (N : ℝ) + 2 * (N : ℝ) / ((N : ℝ) - 2) = 0 := by
        ring
      rw [hexp, Real.rpow_zero]
    have hscale_grad : (K * r⁻¹) ^ 2 * r ^ N = 1 := by
      rw [mul_pow, inv_pow, ← Real.rpow_natCast K 2, ← Real.rpow_natCast r 2,
        ← Real.rpow_natCast r N, ← Real.rpow_neg hr_pos.le]
      dsimp only [r]
      rw [← Real.rpow_mul hK_pos.le, ← Real.rpow_mul hK_pos.le,
        ← Real.rpow_add hK_pos, ← Real.rpow_add hK_pos]
      have hexp : ((2 : ℕ) : ℝ) + -(2 : ℝ) / ((N : ℝ) - 2) * -((2 : ℕ) : ℝ) +
          -(2 : ℝ) / ((N : ℝ) - 2) * (N : ℝ) = 0 := by
        push_cast
        field_simp [hN2_pos.ne']
        ring
      rw [hexp, Real.rpow_zero]
    let u : E → ℝ := fun x => K * φ (r⁻¹ • x)
    let v : E → ℝ := fun x => c * u x
    have hφ_diff : Differentiable ℝ (φ : E → ℝ) :=
      (φ.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
    have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u :=
      contDiff_const.mul (φ.contDiff.comp (contDiff_id.const_smul r⁻¹))
    have hu_supp : HasCompactSupport u :=
      (φ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr_pos.ne'))).mul_left
    have hv_smooth : ContDiff ℝ (⊤ : ℕ∞) v := contDiff_const.mul hu_smooth
    have hv_supp : HasCompactSupport v := hu_supp.mul_left
    have hu_diff : Differentiable ℝ u := hu_smooth.differentiable (by simp)
    have hu_norm : d12Norm u = Cφ := d12Norm_scale hφ_diff hr_pos hscale_grad
    have hv_norm : d12Norm v = c * Cφ := by
      rw [show v = fun x => c * u x from rfl, d12Norm_const_mul c hu_diff,
        abs_of_pos hc_pos, hu_norm]
    have huv_norm : d12Norm (u - v) = (1 / (4 * (m : ℝ))) * Cφ := by
      have hsub_eq : u - v = fun x => (1 - c) * u x := by
        ext x
        dsimp only [v, Pi.sub_apply]
        ring
      rw [hsub_eq, d12Norm_const_mul (1 - c) hu_diff, hu_norm]
      have h1c : |1 - c| = 1 / (4 * (m : ℝ)) := by
        dsimp only [c]
        rw [show (1 : ℝ) - (1 + 1 / (4 * (m : ℝ))) = -(1 / (4 * (m : ℝ))) by ring,
          abs_neg, abs_of_pos (by positivity)]
      rw [h1c]
    have hu_le : d12Norm u ≤ 2 * Cφ + 1 := by linarith
    have hv_le : d12Norm v ≤ 2 * Cφ + 1 := by
      rw [hv_norm]
      nlinarith
    have huv_lt : d12Norm (u - v) < δ := by
      rw [huv_norm]
      have h1 : Cφ / (4 * δ) < (m : ℝ) := by linarith
      have h2 : Cφ < (m : ℝ) * (4 * δ) := (div_lt_iff₀ (by positivity)).mp h1
      rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
      linarith
    refine ⟨u, v, hu_smooth, hu_supp, hv_smooth, hv_supp, hu_le, hv_le, huv_lt, ?_⟩
    -- Compute nemytskii F u
    have hGu_eq : nemytskii F u = ∫ y, (φ y) ^ p * Real.sin (K * φ y) := by
      have := nemytskii_scale hK_pos hr_pos hscale_p 1 zero_lt_one φ (fun y => φ.nonneg)
      simpa only [one_mul, Real.one_rpow] using this
    have hsinK : Real.sin K = 0 := by
      dsimp only [K]
      rw [show 2 * Real.pi * (m : ℝ) = 0 + (m : ℝ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_zero]
    have hGu_bound : |nemytskii F u| ≤ (1 / 4 : ℝ) * V := by
      rw [hGu_eq]
      let g : E → ℝ := fun y => (φ y) ^ p * Real.sin (K * φ y)
      have hcompl : ∀ y, y ∉ A → g y = 0 := by
        intro y hy
        dsimp only [g, A, Set.mem_sdiff] at hy ⊢
        by_cases hball : y ∈ ball (0 : E) rOut
        · have hcb : y ∈ closedBall (0 : E) 1 := by
            by_contra hnot
            exact hy ⟨hball, hnot⟩
          have hφ1 : φ y = 1 := φ.one_of_mem_closedBall hcb
          rw [hφ1, mul_one, hsinK, mul_zero]
        · have hφ0 : φ y = 0 := by
            by_contra hne
            have : y ∈ Function.support φ := hne
            rw [φ.support_eq] at this
            exact hball this
          rw [hφ0, Real.zero_rpow hp.ne', zero_mul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, ← Real.norm_eq_abs]
      calc ‖∫ y in A, g y‖ ≤ 1 * volume.real A := by
            refine norm_setIntegral_le_of_norm_le_const hA_lt_top (fun y _ => ?_)
            dsimp only [g]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg φ.nonneg p)]
            calc (φ y) ^ p * |Real.sin (K * φ y)|
                ≤ (φ y) ^ p * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
                  (Real.rpow_nonneg φ.nonneg p)
              _ = (φ y) ^ p := mul_one _
              _ ≤ 1 ^ p := Real.rpow_le_rpow φ.nonneg φ.le_one hp.le
              _ = 1 := Real.one_rpow p
        _ = (1 / 4 : ℝ) * V := by rw [one_mul, hvol_A]
    -- Compute nemytskii F v
    have hGv_eq : nemytskii F v = c ^ p * ∫ y, (φ y) ^ p * Real.sin ((c * K) * φ y) := by
      have hv_eq : v = fun x => (c * K) * φ (r⁻¹ • x) := by
        ext x
        dsimp only [v, u]
        ring
      rw [hv_eq]
      exact nemytskii_scale hK_pos hr_pos hscale_p c hc_pos φ (fun y => φ.nonneg)
    have hsin_cK : Real.sin (c * K) = 1 := by
      have hcK : c * K = Real.pi / 2 + (m : ℝ) * (2 * Real.pi) := by
        dsimp only [c, K]
        field_simp [hm_pos.ne']
        ring
      rw [hcK, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have hGv_lb : (3 / 4 : ℝ) * V ≤ nemytskii F v := by
      rw [hGv_eq]
      let g : E → ℝ := fun y => (φ y) ^ p * Real.sin ((c * K) * φ y)
      have hg_cont : Continuous g :=
        (φ.continuous.rpow_const fun _ => Or.inr hp.le).mul
          (Real.continuous_sin.comp (continuous_const.mul φ.continuous))
      have hcompl : ∀ y, y ∉ ball (0 : E) rOut → g y = 0 := by
        intro y hy
        dsimp only [g]
        have hφ0 : φ y = 0 := by
          by_contra hne
          have : y ∈ Function.support φ := hne
          rw [φ.support_eq] at this
          exact hy this
        rw [hφ0, Real.zero_rpow hp.ne', zero_mul]
      have hint_eq : ∫ y, g y = ∫ y in ball (0 : E) rOut, g y :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).symm
      have hunion : ball (0 : E) rOut = closedBall (0 : E) 1 ∪ A :=
        (Set.union_sdiff_cancel hsub).symm
      have hdisj : Disjoint (closedBall (0 : E) 1) A := disjoint_sdiff_self_right
      have hA_meas : MeasurableSet A := measurableSet_ball.diff measurableSet_closedBall
      have hint_cb : IntegrableOn g (closedBall (0 : E) 1) :=
        hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 1)
      have hint_A : IntegrableOn g A :=
        (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) rOut)).mono_set
          (Set.sdiff_subset.trans ball_subset_closedBall)
      have hsplit : ∫ y, g y = (∫ y in closedBall (0 : E) 1, g y) + ∫ y in A, g y := by
        rw [hint_eq, hunion, setIntegral_union hdisj hA_meas hint_cb hint_A]
      have hcb_val : ∫ y in closedBall (0 : E) 1, g y = V := by
        have h1 : ∀ y ∈ closedBall (0 : E) 1, g y = 1 := by
          intro y hy
          dsimp only [g]
          rw [φ.one_of_mem_closedBall hy, Real.one_rpow, one_mul, mul_one, hsin_cK]
        rw [setIntegral_congr_fun measurableSet_closedBall h1, setIntegral_const, smul_eq_mul,
          mul_one, hvol_closed]
      have hA_bound : |∫ y in A, g y| ≤ (1 / 4 : ℝ) * V := by
        rw [← Real.norm_eq_abs]
        calc ‖∫ y in A, g y‖ ≤ 1 * volume.real A := by
              refine norm_setIntegral_le_of_norm_le_const hA_lt_top (fun y _ => ?_)
              dsimp only [g]
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg φ.nonneg p)]
              calc (φ y) ^ p * |Real.sin (c * K * φ y)|
                  ≤ (φ y) ^ p * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
                    (Real.rpow_nonneg φ.nonneg p)
                _ = (φ y) ^ p := mul_one _
                _ ≤ 1 ^ p := Real.rpow_le_rpow φ.nonneg φ.le_one hp.le
                _ = 1 := Real.one_rpow p
          _ = (1 / 4 : ℝ) * V := by rw [one_mul, hvol_A]
      have hint_lb : (3 / 4 : ℝ) * V ≤ ∫ y, g y := by
        have := (abs_le.mp hA_bound).1
        linarith
      have hcp : (1 : ℝ) ≤ c ^ p := Real.one_le_rpow hc_ge_one hp.le
      calc (3 / 4 : ℝ) * V = 1 * ((3 / 4 : ℝ) * V) := (one_mul _).symm
        _ ≤ c ^ p * ∫ y, g y := mul_le_mul hcp hint_lb (by positivity) (by positivity)
    have hGu_le : nemytskii F u ≤ (1 / 4 : ℝ) * V := (abs_le.mp hGu_bound).2
    have hdiff : (1 / 2 : ℝ) * V ≤ nemytskii F v - nemytskii F u := by linarith
    calc (1 / 2 : ℝ) * V ≤ nemytskii F v - nemytskii F u := hdiff
      _ ≤ |nemytskii F v - nemytskii F u| := le_abs_self _
      _ = |nemytskii F u - nemytskii F v| := abs_sub_comm _ _
