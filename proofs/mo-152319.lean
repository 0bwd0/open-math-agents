import OMAStatements.S_mo_152319

open MeasureTheory intervalIntegral
open scoped Topology

namespace OMA_mo_152319

private lemma hasDerivAt_pos_rpow {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (max s 0) ^ p) (p * (max t 0) ^ (p - 1)) t := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hmem : Set.Iio (0 : ℝ) ∈ 𝓝 t := isOpen_Iio.mem_nhds ht
    have heq : (fun s : ℝ => (max s 0) ^ p) =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.eventually_of_mem hmem fun s (hs : s < 0) => by
        dsimp only
        rw [max_eq_right hs.le, Real.zero_rpow hp0]
    have h0 : p * (max t 0) ^ (p - 1) = 0 := by
      rw [max_eq_right ht.le, Real.zero_rpow hp1, mul_zero]
    rw [h0]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [max_self, Real.zero_rpow hp1, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Continuous (fun h : ℝ => (max h 0) ^ (p - 1)) :=
      (continuous_id.max continuous_const).rpow_const fun _ => Or.inr (by linarith)
    have hpow_lim : Filter.Tendsto (fun h : ℝ => (max h 0) ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have htend := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      simpa [Real.zero_rpow hp1] using htend
    refine hpow_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rcases le_or_gt h 0 with hh0 | hh0
    · simp [max_eq_right hh0, Real.zero_rpow hp0, Real.zero_rpow hp1]
    · rw [max_eq_left hh0.le, zero_add, max_self, Real.zero_rpow hp0, sub_zero, smul_eq_mul,
        max_eq_left hh0.le, ← Real.rpow_neg_one h, ← Real.rpow_add hh0, add_comm (-1 : ℝ) p,
        sub_eq_add_neg]
  · have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht
    have heq : (fun s : ℝ => (max s 0) ^ p) =ᶠ[𝓝 t] fun s => s ^ p :=
      Filter.eventually_of_mem hmem fun s (hs : 0 < s) => by
        dsimp only
        rw [max_eq_left hs.le]
    rw [max_eq_left ht.le]
    exact (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).congr_of_eventuallyEq heq

private lemma contDiff_pos_rpow {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (fun s : ℝ => (max s 0) ^ p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_pos_rpow hp t).differentiableAt, ?_⟩
  have hderiv : deriv (fun s : ℝ => (max s 0) ^ p) = fun t => p * (max t 0) ^ (p - 1) :=
    funext fun t => (hasDerivAt_pos_rpow hp t).deriv
  rw [hderiv]
  exact continuous_const.mul ((continuous_id.max continuous_const).rpow_const fun _ =>
    Or.inr (by linarith))

end OMA_mo_152319

theorem OMA.solution : type_of% @OMA.S_mo_152319.main := by
  intro a b ha hb
  let f : ℝ → ℝ → ℝ := fun x y => (max (x - y) 0) ^ (a + b - 1) * (b * x + a * y)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => (max (p.1 - p.2) 0) ^ (a + b - 1)) :=
      (OMA_mo_152319.contDiff_pos_rpow (by linarith)).comp (contDiff_fst.sub contDiff_snd)
    have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ => b * p.1 + a * p.2) :=
      (contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)
    exact (h1.mul h2).contDiffOn
  · intro x _ _
    simp [f, Real.zero_rpow (by linarith : a + b - 1 ≠ 0)]
  · intro x y hy hyx hx1
    rcases eq_or_lt_of_le hyx with rfl | hlt
    · simp [f, Real.zero_rpow (by linarith : a + b - 1 ≠ 0)]
    · have hxy_pos : 0 < x - y := sub_pos.mpr hlt
      have hf_eq : f x y = (x - y) ^ (a + b - 1) * (b * x + a * y) := by
        simp [f, max_eq_left hxy_pos.le]
      have hI1 : (∫ s in y..x, f s y) =
          y * (x - y) ^ (a + b) + b / (a + b + 1) * (x - y) ^ (a + b + 1) := by
        have hcongr : Set.EqOn (fun s => f s y)
            (fun s => (a + b) * y * (s - y) ^ (a + b - 1) + b * (s - y) ^ (a + b))
            (Set.uIcc y x) := by
          intro s hs
          rw [Set.uIcc_of_le hyx] at hs
          simp only [f, max_eq_left (sub_nonneg.mpr hs.1)]
          rcases eq_or_lt_of_le hs.1 with rfl | hys
          · simp [Real.zero_rpow (by linarith : a + b - 1 ≠ 0),
              Real.zero_rpow (by linarith : a + b ≠ 0)]
          · have hsy : 0 < s - y := sub_pos.mpr hys
            have hpow : (s - y) ^ (a + b) = (s - y) * (s - y) ^ (a + b - 1) := by
              conv_rhs => lhs; rw [← Real.rpow_one (s - y)]
              rw [← Real.rpow_add hsy]
              congr 1; ring
            rw [hpow]
            ring
        rw [intervalIntegral.integral_congr hcongr]
        have hint1 : IntervalIntegrable (fun s => (a + b) * y * (s - y) ^ (a + b - 1)) volume y x := by
          refine ContinuousOn.intervalIntegrable ?_
          refine continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const
            fun _ _ => Or.inr (by linarith))
        have hint2 : IntervalIntegrable (fun s => b * (s - y) ^ (a + b)) volume y x := by
          refine ContinuousOn.intervalIntegrable ?_
          refine continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const
            fun _ _ => Or.inr (by linarith))
        rw [intervalIntegral.integral_add hint1 hint2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun u => u ^ (a + b - 1)) y,
          intervalIntegral.integral_comp_sub_right (fun u => u ^ (a + b)) y,
          sub_self, integral_rpow (Or.inl (by linarith)),
          integral_rpow (Or.inl (by linarith))]
        rw [Real.zero_rpow (by linarith : a + b - 1 + 1 ≠ 0),
          Real.zero_rpow (by linarith : a + b + 1 ≠ 0), sub_zero, sub_zero]
        have hab1 : a + b - 1 + 1 = a + b := by ring
        rw [hab1]
        have hne1 : a + b ≠ 0 := by linarith
        have hne2 : a + b + 1 ≠ 0 := by linarith
        field_simp [hne1, hne2]
      have hI2 : (∫ s in y..x, f x s) =
          x * (x - y) ^ (a + b) - a / (a + b + 1) * (x - y) ^ (a + b + 1) := by
        have hcongr : Set.EqOn (fun s => f x s)
            (fun s => (a + b) * x * (x - s) ^ (a + b - 1) - a * (x - s) ^ (a + b))
            (Set.uIcc y x) := by
          intro s hs
          rw [Set.uIcc_of_le hyx] at hs
          simp only [f, max_eq_left (sub_nonneg.mpr hs.2)]
          rcases eq_or_lt_of_le hs.2 with rfl | hsx
          · simp [Real.zero_rpow (by linarith : a + b - 1 ≠ 0),
              Real.zero_rpow (by linarith : a + b ≠ 0)]
          · have hxs : 0 < x - s := sub_pos.mpr hsx
            have hpow : (x - s) ^ (a + b) = (x - s) * (x - s) ^ (a + b - 1) := by
              conv_rhs => lhs; rw [← Real.rpow_one (x - s)]
              rw [← Real.rpow_add hxs]
              congr 1; ring
            rw [hpow]
            ring
        rw [intervalIntegral.integral_congr hcongr]
        have hint1 : IntervalIntegrable (fun s => (a + b) * x * (x - s) ^ (a + b - 1)) volume y x := by
          refine ContinuousOn.intervalIntegrable ?_
          refine continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
            fun _ _ => Or.inr (by linarith))
        have hint2 : IntervalIntegrable (fun s => a * (x - s) ^ (a + b)) volume y x := by
          refine ContinuousOn.intervalIntegrable ?_
          refine continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
            fun _ _ => Or.inr (by linarith))
        rw [intervalIntegral.integral_sub hint1 hint2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun u => u ^ (a + b - 1)) x,
          intervalIntegral.integral_comp_sub_left (fun u => u ^ (a + b)) x,
          sub_self, integral_rpow (Or.inl (by linarith)),
          integral_rpow (Or.inl (by linarith))]
        rw [Real.zero_rpow (by linarith : a + b - 1 + 1 ≠ 0),
          Real.zero_rpow (by linarith : a + b + 1 ≠ 0), sub_zero, sub_zero]
        have hab1 : a + b - 1 + 1 = a + b := by ring
        rw [hab1]
        have hne1 : a + b ≠ 0 := by linarith
        have hne2 : a + b + 1 ≠ 0 := by linarith
        field_simp [hne1, hne2]
      rw [hf_eq, hI1, hI2]
      have hpow : (x - y) ^ (a + b) = (x - y) * (x - y) ^ (a + b - 1) := by
        conv_rhs => lhs; rw [← Real.rpow_one (x - y)]
        rw [← Real.rpow_add hxy_pos]
        congr 1; ring
      have hpow1 : (x - y) ^ (a + b + 1) = (x - y) * (x - y) * (x - y) ^ (a + b - 1) := by
        rw [show a + b + 1 = (2 : ℕ) + (a + b - 1) by norm_num; ring,
          Real.rpow_add hxy_pos, Real.rpow_natCast]
        ring
      rw [hpow, hpow1]
      field_simp [hxy_pos.ne']
      ring
  · rintro ⟨C, hC⟩
    have h10 := hC 1 0 (le_refl 0) zero_le_one (le_refl 1)
    have h1half := hC 1 (1 / 2) (by norm_num) (by norm_num) (le_refl 1)
    simp only [f, sub_zero, max_eq_left zero_le_one, Real.one_rpow, one_mul, mul_one,
      mul_zero, add_zero] at h10
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (a + b - 1) := by positivity
    simp only [f, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1half
    rw [mul_comm ((1 / 2 : ℝ) ^ (a + b - 1))] at h1half
    have hcancel := mul_right_cancel₀ hpos.ne' h1half
    linarith
