import OMAStatements.S_mo_129248
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_129248.main := by
  let φ : ContDiffBump (3 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hφs : ∀ s : ℝ, φ s ≠ 0 ↔ |s - 3| < 2 := by
    intro s
    have := φ.support_eq
    rw [Set.ext_iff] at this
    simpa [Real.dist_eq] using this s
  let W : SchwartzMap ℝ ℝ := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have hW : ∀ s, W s = φ s := fun s => rfl
  refine ⟨W, fun s => by rw [hW]; exact φ.nonneg, ?_, ?_⟩
  · intro h
    have h1 : φ 1 = 0 := by
      by_contra hc
      have := (hφs 1).1 hc
      norm_num [abs_of_neg] at this
    have h2 : φ 2 = 1 := φ.one_of_mem_closedBall (by simp [Real.dist_eq]; norm_num)
    obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_slope (⇑φ) (by norm_num : (1:ℝ) < 2)
      (φ.continuous.continuousOn) ((φ.contDiff (n := 1)).differentiable one_ne_zero).differentiableOn
    have := h 1 c (by linarith [hc.1])
    have heq : (⇑W) = ⇑φ := funext hW
    rw [heq, iteratedDeriv_one, hdc, h1, h2] at this
    norm_num at this
  · intro n t ht
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x 0) := by fun_prop
    have hgc : Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) => (x 0) ^ 2 * W (‖x‖ ^ 2 / 2)) := by
      simp only [hW]
      exact (hc0.pow 2).mul (φ.continuous.comp (by fun_prop))
    have hgs : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin (n + 1)) => (x 0) ^ 2 * W (‖x‖ ^ 2 / 2)) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 4) fun x hx => ?_
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have : φ (‖x‖ ^ 2 / 2) = 0 := by
        by_contra hc
        have h3 := (hφs _).1 hc
        rw [abs_lt] at h3
        nlinarith
      simp [hW, this]
    have hgnn : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), 0 ≤ (x 0) ^ 2 * W (‖x‖ ^ 2 / 2) := fun x =>
      mul_nonneg (sq_nonneg _) (by rw [hW]; exact φ.nonneg)
    have hcosc : Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) => Real.cos (t * x 0)) := by fun_prop
    have hint1 := hgc.integrable_of_hasCompactSupport hgs (μ := volume)
    have hk : Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) => 1 - |Real.cos (t * x 0)|) := by
      fun_prop
    -- a point where the integrand of the gap is positive
    have hpt : ∃ x0 : ℝ, 2 < x0 ^ 2 ∧ x0 ^ 2 < 10 ∧ Real.sin (t * x0) ≠ 0 := by
      by_cases hs : Real.sin (t * 2) = 0
      · have ht2 : Real.pi ≤ t * 2 := by
          by_contra hlt
          exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne' hs
        have hcos : Real.cos (t * 2) ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq (t * 2)]
        refine ⟨2 + Real.pi / (4 * t), ?_, ?_, ?_⟩
        · have : 0 < Real.pi / (4 * t) := by positivity
          nlinarith
        · have h1 : Real.pi / (4 * t) ≤ 1 / 2 := by
            rw [div_le_iff₀ (by positivity)]; linarith
          have : 0 < Real.pi / (4 * t) := by positivity
          nlinarith
        · have : t * (2 + Real.pi / (4 * t)) = t * 2 + Real.pi / 4 := by
            field_simp
          rw [this, Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four, hs]
          intro h0
          have hsq : Real.cos (t * 2) * (Real.sqrt 2 / 2) = 0 := by linarith
          rcases mul_eq_zero.1 hsq with h | h
          · rw [h] at hcos; norm_num at hcos
          · have := Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2); linarith
      · exact ⟨2, by norm_num, by norm_num, hs⟩
    obtain ⟨x0, hx1, hx2, hsin⟩ := hpt
    have hpos : 0 < ∫ x : EuclideanSpace ℝ (Fin (n + 1)), (x 0) ^ 2 * W (‖x‖ ^ 2 / 2) * (1 - |Real.cos (t * x 0)|) := by
      refine (hgc.mul hk).integral_pos_of_hasCompactSupport_nonneg_nonzero
        hgs.mul_right (fun x => mul_nonneg (hgnn x) (by simp [Real.abs_cos_le_one]))
        (x := EuclideanSpace.single 0 x0) ?_
      simp only [PiLp.single_apply, if_true, PiLp.norm_single,
        Real.norm_eq_abs, sq_abs, hW]
      have hx0 : x0 ^ 2 ≠ 0 := by positivity
      have hφ : φ (x0 ^ 2 / 2) ≠ 0 := (hφs _).2 (by rw [abs_lt]; constructor <;> linarith)
      have hcs : 1 - |Real.cos (t * x0)| ≠ 0 := by
        have h1 : Real.cos (t * x0) ^ 2 < 1 := by
          have := Real.sin_sq_add_cos_sq (t * x0)
          have : 0 < Real.sin (t * x0) ^ 2 := by positivity
          linarith
        have : |Real.cos (t * x0)| < 1 := by
          rw [← sq_lt_one_iff_abs_lt_one]; exact h1
        linarith
      exact mul_ne_zero (mul_ne_zero hx0 hφ) hcs
    have hle : |∫ x : EuclideanSpace ℝ (Fin (n + 1)), (x 0) ^ 2 * W (‖x‖ ^ 2 / 2) * Real.cos (t * x 0)| ≤
        ∫ x : EuclideanSpace ℝ (Fin (n + 1)), (x 0) ^ 2 * W (‖x‖ ^ 2 / 2) * |Real.cos (t * x 0)| := by
      refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [abs_mul, abs_of_nonneg (hgnn x)]
    have hsplit : ∫ x : EuclideanSpace ℝ (Fin (n + 1)), (x 0) ^ 2 * W (‖x‖ ^ 2 / 2) * (1 - |Real.cos (t * x 0)|) =
        (∫ x : EuclideanSpace ℝ (Fin (n + 1)), (x 0) ^ 2 * W (‖x‖ ^ 2 / 2)) -
          ∫ x : EuclideanSpace ℝ (Fin (n + 1)), (x 0) ^ 2 * W (‖x‖ ^ 2 / 2) * |Real.cos (t * x 0)| := by
      rw [← integral_sub hint1]
      · congr 1; ext x; simp only; ring
      · exact (hgc.mul hcosc.abs).integrable_of_hasCompactSupport hgs.mul_right
    linarith
