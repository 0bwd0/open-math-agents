import OMAStatements.S_mo_320911

-- The regularity of ODE with Zygmund coefficients. Credit: @WaHulu.
open Real Set Filter OMA.S_mo_320911
open scoped Topology

namespace Mo320911

/-- Centered second difference of the scalar vector field. -/
private noncomputable def diff (x h : ℝ) :=
  negMulLog (x + h) + negMulLog (x - h) - 2 * negMulLog x

-- The logarithmic correction is linear, so its second difference vanishes.
private lemma diff_scale (r x h : ℝ) :
    diff (r * x) (r * h) = r * diff x h := by
  simp only [diff, ← mul_add, ← mul_sub, negMulLog_mul]
  ring

-- The two tangent inequalities for log give a quadratic-linear sandwich.
private lemma field_bounds {x : ℝ} (hx : 0 ≤ x) :
    -x * (x - 1) ≤ negMulLog x ∧ negMulLog x ≤ 1 - x := by
  refine ⟨?_, negMulLog_le_one_sub_self hx⟩
  rcases hx.eq_or_lt with rfl | hp
  · simp
  exact mul_le_mul_of_nonpos_left (log_le_sub_one_of_pos hp) (neg_nonpos.mpr hx)

private lemma unit_bound (t : ℝ) : |diff t 1| ≤ 24 := by
  by_cases ht : |t| ≤ 2
  · have local_bound (x : ℝ) (hx : |x| ≤ 3) : |negMulLog x| ≤ 6 := by
      have hb := field_bounds (abs_nonneg x)
      have h : |negMulLog (abs x)| ≤ 6 := abs_le.mpr ⟨by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx) (abs_nonneg x)],
        by linarith [abs_nonneg x]⟩
      simpa [negMulLog, abs_mul, log_abs] using h
    obtain ⟨lo, hi⟩ := abs_le.mp ht
    have b₁ := abs_le.mp (local_bound (t + 1) (abs_le.mpr (by grind)))
    have b₂ := abs_le.mp (local_bound (t - 1) (abs_le.mpr (by grind)))
    have b₀ := abs_le.mp (local_bound t (by linarith))
    unfold diff
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Rescaling by t puts both arguments within one unit of 1.
  have ht₀ : 0 < |t| := by linarith
  let u := t⁻¹
  have hu : |u| < 1 := by
    rw [abs_inv, inv_lt_one₀ ht₀]
    linarith
  obtain ⟨lo, hi⟩ := abs_lt.mp hu
  have hb : |diff 1 u| ≤ 2 * |u| := by
    have plus := field_bounds (x := 1 + u) (by linarith)
    have minus := field_bounds (x := 1 - u) (by linarith)
    simp only [diff, negMulLog_one, mul_zero, sub_zero, abs_le]
    constructor <;> nlinarith [sq_abs u, abs_nonneg u,
      mul_nonneg (abs_nonneg u) (sub_nonneg.mpr hu.le)]
  have he := diff_scale t 1 u
  have htu : t * u = 1 := mul_inv_cancel₀ (abs_pos.mp ht₀)
  rw [mul_one, htu] at he
  rw [he, abs_mul]
  nlinarith [mul_le_mul_of_nonneg_left hb ht₀.le,
    show |t| * |u| = 1 by simp [← abs_mul, htu]]

private lemma field_zygmund :
    ZygmundOn (fun p : ℝ × ℝ => negMulLog p.1) univ := by
  refine ⟨(continuous_negMulLog.comp continuous_fst).continuousOn, 24, ?_⟩
  intro x h _ _ _
  change |diff x.1 h.1| ≤ 24 * ‖h‖
  by_cases hz : h.1 = 0
  · simp [hz, diff, ← two_mul, norm_nonneg]
  have he := diff_scale h.1 (x.1 / h.1) 1
  rw [mul_div_cancel₀ _ hz, mul_one] at he
  rw [he, abs_mul]
  nlinarith [mul_le_mul_of_nonneg_left (unit_bound (x.1 / h.1))
    (abs_nonneg h.1), show |h.1| ≤ ‖h‖ from norm_fst_le h]

-- The field points upwards at s, so a trajectory starting there stays
-- above s. This makes the logarithmic first integral valid throughout.
private lemma endpoint {y : ℝ → ℝ} {s T : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hT : 0 ≤ T) (hy : y 0 = s)
    (dy : ∀ t ∈ Icc 0 T, HasDerivAt y (negMulLog (y t)) t) :
    y T = s ^ exp (-T) := by
  have bound : ∀ ⦃t⦄, t ∈ Icc 0 T → s ≤ y t := by
    apply image_le_of_deriv_right_lt_deriv_boundary' continuousOn_const
      (fun t _ => (hasDerivAt_const t s).hasDerivWithinAt) hy.ge
      (fun t ht => (dy t ht).continuousAt.continuousWithinAt)
      (fun t ht => (dy t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    intro t _ he
    change s = y t at he
    rw [← he, negMulLog_eq_neg]
    exact neg_pos.mpr (mul_log_neg hs hs₁)
  have dH (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun u => exp u * log (y u)) 0 t := by
    have hp := (hs.trans_le (bound ht)).ne'
    apply ((hasDerivAt_exp t).mul ((dy t ht).log hp)).congr_deriv
    unfold negMulLog
    field_simp
    ring
  have he := constant_of_has_deriv_right_zero
    (fun t ht => (dH t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dH t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    T (right_mem_Icc.mpr hT)
  simp only [exp_zero, one_mul, hy] at he
  rw [rpow_def_of_pos hs, ← he, exp_neg]
  field_simp
  exact (exp_log (hs.trans_le (bound (right_mem_Icc.mpr hT)))).symm

end Mo320911

open Mo320911

theorem OMA.solution : type_of% @OMA.S_mo_320911.main := by
  refine ⟨_, field_zygmund, ?_⟩
  rintro ε hε φ ⟨flow, init⟩ ⟨cont, C, diff_le⟩
  let T := ε / 2
  let a := exp (-T)
  have hT : 0 < T := half_pos hε
  have hTε : T < ε := half_lt_self hε
  have ha : 0 < a := exp_pos _
  have ha₁ : a < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hT)
  have ball {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : 0 ≤ s) (hsε : s < ε) :
      (t, s) ∈ Metric.ball (0 : ℝ × ℝ) ε := by
    simpa [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
      abs_of_nonneg ht.1, abs_of_nonneg hs] using
      And.intro (ht.2.trans_lt hTε) hsε
  have formula {s : ℝ} (hs : 0 < s) (hsε : s < ε) (hs₁ : s < 1) :
      φ (T, s) = s ^ a :=
    endpoint (y := fun t => φ (t, s)) hs hs₁ hT.le
      (init s (ball (left_mem_Icc.mpr hT.le) hs.le hsε))
      (fun t ht => flow (t, s) (ball ht hs.le hsε))
  have small : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ 2 * s < ε ∧ 2 * s < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos (lt_min hε zero_lt_one))]
      with s ⟨hs, hr⟩
    exact ⟨hs, by linarith [min_le_left ε 1], by linarith [min_le_right ε 1]⟩
  have atT := right_mem_Icc.mpr hT.le
  have hcont := cont.continuousAt
    (Metric.isOpen_ball.mem_nhds (ball atT le_rfl hε))
  have limφ : Tendsto (fun s => φ (T, s)) (𝓝[>] 0) (𝓝 (φ (T, 0))) :=
    (hcont.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have limpow {b : ℝ} (hb : 0 < b) :
      Tendsto (fun s : ℝ => s ^ b) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt, zero_rpow hb.ne'] using
      (continuousAt_rpow_const 0 b (.inr hb.le)).continuousWithinAt
        (s := Ioi 0)
  have zero : φ (T, 0) = 0 := by
    apply tendsto_nhds_unique limφ ((limpow ha).congr' ?_)
    filter_upwards [small] with s ⟨hs, hε₂, h₁₂⟩
    exact (formula hs (by linarith) (by linarith)).symm
  -- Divide the second difference at s by s^a, then let s decrease to zero.
  have est : ∀ᶠ s : ℝ in 𝓝[>] 0, 2 - 2 ^ a ≤ C * s ^ (1 - a) := by
    filter_upwards [small] with s ⟨hs, hε₂, h₁₂⟩
    have hp : 0 < 2 * s := by positivity
    have plus : (T, s) + (0, s) = (T, 2 * s) := by ext <;> simp [two_mul]
    have minus : (T, s) - (0, s) = (T, 0) := by ext <;> simp
    have hd := diff_le (T, s) (0, s) (ball atT hs.le (by linarith))
      (plus ▸ ball atT hp.le hε₂) (minus ▸ ball atT le_rfl hε)
    rw [plus, minus, zero, formula hp hε₂ h₁₂,
      formula hs (by linarith) (by linarith),
      mul_rpow (by norm_num) hs.le] at hd
    simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hs, hs.le] at hd
    apply (mul_le_mul_iff_left₀ (rpow_pos_of_pos hs a)).mp
    rw [mul_assoc, ← rpow_add hs, sub_add_cancel, rpow_one]
    linarith [(abs_le.mp hd).1]
  have limC := (limpow (sub_pos.mpr ha₁)).const_mul C
  have h : 2 - 2 ^ a ≤ C * 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds limC est
  linarith [show (2 : ℝ) ^ a < 2 by
    simpa using rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ha₁]
