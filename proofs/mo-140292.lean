import OMAStatements.S_mo_140292
import Mathlib

open OMA.S_mo_140292 MeasureTheory Set Filter Topology

private lemma F_eq_fract_of_not_int (x : ℝ) (hx : ∀ n : ℤ, x ≠ n) :
    F x = Int.fract x := by
  set t := Int.fract x
  set n := ⌊x⌋
  have hxt : x = t + (n : ℝ) := (Int.fract_add_floor x).symm
  have ht0 : 0 < t := by
    rcases lt_or_eq_of_le (Int.fract_nonneg x) with h | h
    · exact h
    · exfalso
      apply hx n
      linarith
  have ht1 : t < 1 := Int.fract_lt_one x
  have hcot : Real.cot (Real.pi * x) = Real.tan (Real.pi / 2 - Real.pi * t) := by
    rw [← Real.tan_inv_eq_cot, hxt, mul_add, mul_comm Real.pi (n : ℝ)]
    rw [Real.tan_periodic.int_mul n (Real.pi * t), Real.tan_pi_div_two_sub]
  have hlo : -(Real.pi / 2) < Real.pi / 2 - Real.pi * t := by
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hhi : Real.pi / 2 - Real.pi * t < Real.pi / 2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  unfold F
  rw [hcot, Real.arctan_tan hlo hhi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

private lemma F_ae_eq_fract :
    F =ᵐ[volume.restrict (Ioi (1 : ℝ))] Int.fract := by
  have hzero : volume (range (Int.cast : ℤ → ℝ)) = 0 :=
    (Set.countable_range _).measure_zero volume
  have hae : ∀ᵐ x ∂volume, x ∉ range (Int.cast : ℤ → ℝ) := by
    rw [ae_iff]
    simpa [Set.range] using hzero
  filter_upwards [ae_restrict_of_ae hae] with x hx
  apply F_eq_fract_of_not_int
  intro n hxn
  exact hx ⟨n, hxn.symm⟩

private lemma integral_F_eq_integral_fract (s : ℂ) :
    (∫ x in Ioi (1 : ℝ), ((1 / 2 - F x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)) =
      ∫ x in Ioi (1 : ℝ), ((1 / 2 - Int.fract x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1) := by
  apply integral_congr_ae
  filter_upwards [F_ae_eq_fract] with x hx
  rw [hx]

private lemma abs_half_sub_fract_le (x : ℝ) : |1 / 2 - Int.fract x| ≤ 1 / 2 := by
  rw [abs_le]
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  constructor <;> linarith

private lemma norm_ofReal_cpow_eq {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ‖(x : ℂ) ^ w‖ = x ^ w.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hx w

private lemma aestronglyMeasurable_ofReal_cpow (w : ℂ) :
    AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ w) (volume.restrict (Ioi (1 : ℝ))) :=
  ContinuousOn.aestronglyMeasurable
    (fun x hx => (Complex.continuousAt_ofReal_cpow_const x w
      (Or.inr (lt_trans zero_lt_one hx).ne')).continuousWithinAt)
    measurableSet_Ioi

private lemma integrableOn_fract_div_cpow {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => ((1 / 2 - Int.fract x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)) (Ioi 1) := by
  have hdom : IntegrableOn (fun x : ℝ => x ^ (-(s.re + 1))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine hdom.mono' ?_ ?_
  · have hm1 : AEStronglyMeasurable (fun x : ℝ => ((1 / 2 - Int.fract x : ℝ) : ℂ))
        (volume.restrict (Ioi (1 : ℝ))) :=
      (Complex.continuous_ofReal.measurable.comp (measurable_const.sub measurable_fract)).aestronglyMeasurable
    have heq : (fun x : ℝ => ((1 / 2 - Int.fract x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)) =
        fun x : ℝ => ((1 / 2 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
      ext x; rw [div_eq_mul_inv, ← Complex.cpow_neg]
    rw [heq]
    exact hm1.mul (aestronglyMeasurable_ofReal_cpow (-(s + 1)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_cpow_eq hx0]
    simp only [Complex.add_re, Complex.one_re]
    rw [Real.rpow_neg hx0.le, ← one_div]
    have hpos : 0 < x ^ (s.re + 1) := Real.rpow_pos_of_pos hx0 _
    exact div_le_div_of_nonneg_right (le_trans (abs_half_sub_fract_le x) (by norm_num)) hpos.le

private lemma integral_Ioc_fract_div_cpow {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (n : ℕ) (hn : 1 ≤ n) :
    s * ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((1 / 2 - Int.fract x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1) =
      (1 / (1 - s)) * ((n : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) +
        (1 / 2) * (n : ℂ) ^ (-s) + (1 / 2) * ((n + 1 : ℕ) : ℂ) ^ (-s) := by
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hcongr :
      (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
          ((1 / 2 - Int.fract x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)) =
        ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
          (((n : ℂ) + 1 / 2) * (x : ℂ) ^ (-(s + 1)) - (x : ℂ) ^ (-s)) := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ x ∂volume, x ≠ ((n + 1 : ℕ) : ℝ) := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with x hx hmem
    rw [Set.uIoc_of_le hle] at hmem
    have hlt : x < ((n + 1 : ℕ) : ℝ) := lt_of_le_of_ne hmem.2 hx
    have hfl : ⌊x⌋ = (n : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by exact_mod_cast hmem.1.le, by exact_mod_cast hlt⟩
    have hfr : Int.fract x = x - (n : ℝ) := by
      rw [Int.fract, hfl]
      norm_cast
    have hx0 : (x : ℂ) ≠ 0 := by
      have : (0 : ℝ) < x := lt_of_le_of_lt (by positivity) hmem.1
      exact Complex.ofReal_ne_zero.mpr this.ne'
    rw [hfr, div_eq_mul_inv, ← Complex.cpow_neg]
    push_cast
    have hmul : (x : ℂ) * (x : ℂ) ^ (-(s + 1)) = (x : ℂ) ^ (-s) := by
      conv_lhs => arg 1; rw [← Complex.cpow_one (x : ℂ)]
      rw [← Complex.cpow_add _ _ hx0]
      congr 1
      ring
    calc
      (1 / 2 - ((x : ℂ) - (n : ℂ))) * (x : ℂ) ^ (-(s + 1))
          = ((n : ℂ) + 1 / 2) * (x : ℂ) ^ (-(s + 1)) - (x : ℂ) * (x : ℂ) ^ (-(s + 1)) := by ring
      _ = ((n : ℂ) + 1 / 2) * (x : ℂ) ^ (-(s + 1)) - (x : ℂ) ^ (-s) := by rw [hmul]
  rw [hcongr]
  let G : ℝ → ℂ := fun x =>
    ((n : ℂ) + 1 / 2) * ((x : ℂ) ^ (-s) / (-s)) - (x : ℂ) ^ (1 - s) / (1 - s)
  have hderiv : ∀ x ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt G (((n : ℂ) + 1 / 2) * (x : ℂ) ^ (-(s + 1)) - (x : ℂ) ^ (-s)) x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (by exact_mod_cast hn) hx.1
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-(s + 1) + 1) / (-(s + 1) + 1))
        ((x : ℂ) ^ (-(s + 1))) x :=
      hasDerivAt_ofReal_cpow_const' hxpos.ne' (by intro h; apply hs0; linear_combination -h)
    have h1' : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s) / (-s)) ((x : ℂ) ^ (-(s + 1))) x := by
      convert h1 using 1
      ext y
      rw [show -(s + 1) + 1 = -s by ring]
    have h2 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s + 1) / (-s + 1)) ((x : ℂ) ^ (-s)) x :=
      hasDerivAt_ofReal_cpow_const' hxpos.ne' (by intro h; apply hs1; linear_combination -h)
    have h2' : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s) / (1 - s)) ((x : ℂ) ^ (-s)) x := by
      convert h2 using 1
      ext y
      rw [show -s + 1 = 1 - s by ring]
    exact (h1'.const_mul _).sub h2'
  have hint : IntervalIntegrable
      (fun x : ℝ => ((n : ℂ) + 1 / 2) * (x : ℂ) ^ (-(s + 1)) - (x : ℂ) ^ (-s))
      volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    have hne : ∀ x ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ), x ≠ 0 := by
      intro x hx
      exact (lt_of_lt_of_le (by exact_mod_cast hn : (0 : ℝ) < n) hx.1).ne'
    have hc1 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-(s + 1))) (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
      fun x hx => (Complex.continuousAt_ofReal_cpow_const x _ (Or.inr (hne x hx))).continuousWithinAt
    have hc2 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s)) (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
      fun x hx => (Complex.continuousAt_ofReal_cpow_const x _ (Or.inr (hne x hx))).continuousWithinAt
    exact (continuousOn_const.mul hc1).sub hc2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [G]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn10 : ((n : ℂ) + 1) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hpow_n : (n : ℂ) ^ (1 - s) = (n : ℂ) * (n : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hn0, Complex.cpow_one]
  have hpow_n1 : ((n : ℂ) + 1) ^ (1 - s) = ((n : ℂ) + 1) * ((n : ℂ) + 1) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hn10, Complex.cpow_one]
  push_cast
  rw [hpow_n, hpow_n1]
  field_simp
  ring

private lemma Z_eq_riemannZeta_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    Z s = riemannZeta s := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; norm_num at hs
  have hs1 : s ≠ 1 := by
    intro h; rw [h] at hs; norm_num at hs
  have hs_pos : 0 < s.re := lt_trans zero_lt_one hs
  have hint : IntegrableOn (fun x : ℝ => ((1 / 2 - Int.fract x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)) (Ioi 1) :=
    integrableOn_fract_div_cpow hs_pos
  have htend_lhs : Tendsto
      (fun N : ℕ => s * ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ),
        ((1 / 2 - Int.fract x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1))
      atTop
      (𝓝 (s * ∫ x in Ioi (1 : ℝ), ((1 / 2 - Int.fract x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1))) := by
    apply Tendsto.const_mul
    exact intervalIntegral_tendsto_integral_Ioi 1 hint
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hpartial : ∀ N : ℕ,
      s * ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ),
          ((1 / 2 - Int.fract x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1) =
        (1 / (1 - s)) * (1 - ((N + 1 : ℕ) : ℂ) ^ (1 - s)) - 1 / 2 +
          (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) ^ (-s)) +
          (1 / 2) * ((N + 1 : ℕ) : ℂ) ^ (-s) := by
    intro N
    have hadj : (∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ),
          ((1 / 2 - Int.fract x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)) =
        ∑ k ∈ Finset.range N, ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ),
          ((1 / 2 - Int.fract x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1) := by
      have h := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun x : ℝ => ((1 / 2 - Int.fract x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1))
        (μ := volume)
        (a := fun k : ℕ => ((k + 1 : ℕ) : ℝ)) (n := N) ?_
      · simpa [add_assoc, one_add_one_eq_two] using h.symm
      · intro k _
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast Nat.le_succ (k + 1))]
        exact hint.mono_set (fun x hx => by
          simp only [mem_Ioi]
          have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          exact lt_of_le_of_lt this hx.1)
    rw [hadj, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range N,
        s * ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ),
            ((1 / 2 - Int.fract x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1) =
          (1 / (1 - s)) * (((k + 1 : ℕ) : ℂ) ^ (1 - s) - ((k + 2 : ℕ) : ℂ) ^ (1 - s)) +
            ((1 / 2) * ((k + 1 : ℕ) : ℂ) ^ (-s) + (1 / 2) * ((k + 2 : ℕ) : ℂ) ^ (-s)) := by
      intro k _
      rw [integral_Ioc_fract_div_cpow hs0 hs1 (k + 1) (Nat.succ_pos k)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have ht1 : ∀ M : ℕ, (∑ k ∈ Finset.range M,
        (((k + 1 : ℕ) : ℂ) ^ (1 - s) - ((k + 2 : ℕ) : ℂ) ^ (1 - s))) =
        1 - ((M + 1 : ℕ) : ℂ) ^ (1 - s) := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, show m + 1 + 1 = m + 2 by omega]
        ring
    have ht2 : ∀ M : ℕ, (∑ k ∈ Finset.range M,
        ((1 / 2) * ((k + 1 : ℕ) : ℂ) ^ (-s) + (1 / 2) * ((k + 2 : ℕ) : ℂ) ^ (-s))) =
        -1 / 2 + (∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℂ) ^ (-s)) +
          (1 / 2) * ((M + 1 : ℕ) : ℂ) ^ (-s) := by
      intro M
      induction M with
      | zero => simp; ring
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, show m + 1 + 1 = m + 2 by omega]
        ring
    rw [ht1 N, ht2 N]
    ring
  have htend_pow : ∀ w : ℂ, w.re < 0 →
      Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℂ) ^ w) atTop (𝓝 0) := by
    intro w hw
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have heq : (fun N : ℕ => ‖((N + 1 : ℕ) : ℂ) ^ w‖) =
        fun N : ℕ => (((N + 1 : ℕ) : ℝ) ^ w.re) := by
      ext N
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      simpa [Complex.ofReal_natCast] using Complex.norm_cpow_eq_rpow_re_of_pos hpos w
    rw [heq]
    have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hw)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [Function.comp_def, neg_neg] using h
  have htend_sum : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hsum : Summable (fun k : ℕ => 1 / ((k : ℂ) + 1) ^ s) := by
      have h := (LSeriesSummable_one_iff.mpr hs)
      rw [LSeriesSummable] at h
      have h' := (summable_nat_add_iff 1).mpr h
      refine h'.congr fun k => ?_
      simp [LSeries.term, one_div]
    have heq : (fun N : ℕ => ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) ^ (-s)) =
        fun N : ℕ => ∑ k ∈ Finset.range N, 1 / ((k : ℂ) + 1) ^ s := by
      ext N
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.cpow_neg, one_div]
      push_cast
      rfl
    rw [heq]
    exact hsum.hasSum.tendsto_sum_nat
  have htend_rhs : Tendsto
      (fun N : ℕ =>
        (1 / (1 - s)) * (1 - ((N + 1 : ℕ) : ℂ) ^ (1 - s)) - 1 / 2 +
          (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) ^ (-s)) +
          (1 / 2) * ((N + 1 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 ((1 / (1 - s)) * (1 - 0) - 1 / 2 + riemannZeta s + (1 / 2) * 0)) := by
    refine (((Tendsto.const_mul _ (tendsto_const_nhds.sub (htend_pow (1 - s) (by simp; linarith)))).sub
      tendsto_const_nhds).add htend_sum).add
      (Tendsto.const_mul _ (htend_pow (-s) (by simp; linarith)))
  have htend_lhs' : Tendsto
      (fun N : ℕ =>
        (1 / (1 - s)) * (1 - ((N + 1 : ℕ) : ℂ) ^ (1 - s)) - 1 / 2 +
          (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) ^ (-s)) +
          (1 / 2) * ((N + 1 : ℕ) : ℂ) ^ (-s))
      atTop
      (𝓝 (s * ∫ x in Ioi (1 : ℝ), ((1 / 2 - Int.fract x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1))) := by
    simpa only [← hpartial] using htend_lhs
  have heq_int := tendsto_nhds_unique htend_lhs' htend_rhs
  unfold Z
  rw [integral_F_eq_integral_fract, heq_int]
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp
  ring

private lemma differentiableAt_integral_fract {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    DifferentiableAt ℂ
      (fun s : ℂ => ∫ x in Ioi (1 : ℝ), ((1 / 2 - Int.fract x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)) s₀ := by
  let δ := s₀.re / 2
  have hδ : 0 < δ := half_pos hs₀
  let S := Metric.ball s₀ δ
  have hS : S ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hδ
  let Φ : ℂ → ℝ → ℂ := fun s x => ((1 / 2 - Int.fract x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)
  let Φ' : ℂ → ℝ → ℂ := fun s x =>
    -((1 / 2 - Int.fract x : ℝ) : ℂ) * ((x : ℂ) ^ (-(s + 1)) * Complex.log (x : ℂ))
  let bound : ℝ → ℝ := fun x => (2 / δ) * x ^ (-(δ / 2 + 1))
  have hbound_int : IntegrableOn bound (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(δ / 2 + 1) < -1) zero_lt_one).const_mul (2 / δ)
  have hderiv : HasDerivAt (fun s => ∫ x in Ioi (1 : ℝ), Φ s x)
      (∫ x in Ioi (1 : ℝ), Φ' s₀ x) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := Φ) (F' := Φ')
      (bound := bound) (μ := volume.restrict (Ioi (1 : ℝ))) hS ?_ ?_ ?_ ?_ hbound_int ?_).2
    · refine Eventually.of_forall fun s => ?_
      have hm1 : AEStronglyMeasurable (fun x : ℝ => ((1 / 2 - Int.fract x : ℝ) : ℂ))
          (volume.restrict (Ioi (1 : ℝ))) :=
        (Complex.continuous_ofReal.measurable.comp (measurable_const.sub measurable_fract)).aestronglyMeasurable
      have heq : Φ s = fun x : ℝ => ((1 / 2 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
        ext x; dsimp only [Φ]; rw [div_eq_mul_inv, ← Complex.cpow_neg]
      rw [heq]
      exact hm1.mul (aestronglyMeasurable_ofReal_cpow (-(s + 1)))
    · exact integrableOn_fract_div_cpow hs₀
    · have hm1 : AEStronglyMeasurable (fun x : ℝ => -((1 / 2 - Int.fract x : ℝ) : ℂ))
          (volume.restrict (Ioi (1 : ℝ))) :=
        (Complex.continuous_ofReal.measurable.comp (measurable_const.sub measurable_fract)).neg.aestronglyMeasurable
      have hm3 : AEStronglyMeasurable (fun x : ℝ => Complex.log (x : ℂ))
          (volume.restrict (Ioi (1 : ℝ))) :=
        (Complex.measurable_log.comp Complex.continuous_ofReal.measurable).aestronglyMeasurable
      exact hm1.mul ((aestronglyMeasurable_ofReal_cpow (-(s₀ + 1))).mul hm3)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
      have hx1 : (1 : ℝ) < x := hx
      have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx1
      have hsre : δ < s.re := by
        have hdist : ‖s - s₀‖ < δ := by
          simpa [dist_eq_norm] using Metric.mem_ball.mp hs
        have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
          simpa using Complex.abs_re_le_norm (s - s₀)
        have h1 : -(s.re - s₀.re) ≤ |s.re - s₀.re| := neg_le_abs _
        dsimp only [δ] at hdist ⊢
        linarith
      dsimp only [Φ', bound]
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_ofReal_cpow_eq hx0, ← Complex.ofReal_log hx0.le, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1.le)]
      have hlog : Real.log x ≤ x ^ (δ / 2) / (δ / 2) := by
        have hε : 0 < δ / 2 := half_pos hδ
        have h1 : Real.log (x ^ (δ / 2)) ≤ x ^ (δ / 2) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)
        rw [Real.log_rpow hx0] at h1
        rw [le_div_iff₀ hε]
        linarith
      have hpow_le : x ^ (-(s + 1)).re ≤ x ^ (-(δ + 1)) := by
        apply Real.rpow_le_rpow_of_exponent_le hx1.le
        simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
        linarith
      have hprod : x ^ (-(δ + 1)) * (x ^ (δ / 2) / (δ / 2)) = (2 / δ) * x ^ (-(δ / 2 + 1)) := by
        rw [mul_div_assoc', ← Real.rpow_add hx0]
        have hexp : -(δ + 1) + δ / 2 = -(δ / 2 + 1) := by ring
        rw [hexp]
        field_simp
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1.le
      have habs_le : |1 / 2 - Int.fract x| ≤ 1 :=
        le_trans (abs_half_sub_fract_le x) (by norm_num)
      have hmul_le : x ^ (-(s + 1)).re * Real.log x ≤ x ^ (-(δ + 1)) * (x ^ (δ / 2) / (δ / 2)) :=
        mul_le_mul hpow_le hlog hlog_nn (Real.rpow_nonneg hx0.le _)
      calc
        |1 / 2 - Int.fract x| * (x ^ (-(s + 1)).re * Real.log x)
            ≤ 1 * (x ^ (-(δ + 1)) * (x ^ (δ / 2) / (δ / 2))) :=
              mul_le_mul habs_le hmul_le
                (mul_nonneg (Real.rpow_nonneg hx0.le _) hlog_nn) zero_le_one
        _ = (2 / δ) * x ^ (-(δ / 2 + 1)) := by rw [one_mul, hprod]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
      have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx
      have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
      have h1 : HasDerivAt (fun w : ℂ => -(w + 1)) (-1) s :=
        ((hasDerivAt_id s).add_const (1 : ℂ)).neg
      have h2 : HasDerivAt (fun w : ℂ => (x : ℂ) ^ (-(w + 1)))
          ((x : ℂ) ^ (-(s + 1)) * Complex.log (x : ℂ) * (-1)) s :=
        h1.const_cpow (Or.inl hxc)
      have h3 : HasDerivAt (fun w : ℂ => ((1 / 2 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(w + 1)))
          (((1 / 2 - Int.fract x : ℝ) : ℂ) * ((x : ℂ) ^ (-(s + 1)) * Complex.log (x : ℂ) * (-1))) s :=
        h2.const_mul _
      have hfun : (fun w : ℂ => Φ w x) =
          fun w : ℂ => ((1 / 2 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(w + 1)) := by
        ext w
        dsimp only [Φ]
        rw [div_eq_mul_inv, ← Complex.cpow_neg]
      have hval : Φ' s x =
          ((1 / 2 - Int.fract x : ℝ) : ℂ) * ((x : ℂ) ^ (-(s + 1)) * Complex.log (x : ℂ) * (-1)) := by
        dsimp only [Φ']
        ring
      rw [hfun, hval]
      exact h3
  exact hderiv.differentiableAt

private lemma isPreconnected_rightHalfPlane_diff_one :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {1}) := by
  let U₁ : Set ℂ := {s | 1 < s.re}
  let U₂ : Set ℂ := {s | 0 < s.re ∧ 0 < s.im}
  let U₃ : Set ℂ := {s | 0 < s.re ∧ s.im < 0}
  let U₄ : Set ℂ := {s | 0 < s.re ∧ s.re < 1}
  have hU₁ : IsPreconnected U₁ :=
    (convex_halfSpace_re_gt 1).isPreconnected
  have hU₂ : IsPreconnected U₂ :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hU₃ : IsPreconnected U₃ :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hU₄ : IsPreconnected U₄ :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have h12 : IsPreconnected (U₁ ∪ U₂) :=
    hU₁.union (2 + Complex.I) (by simp [U₁]) (by simp [U₂]) hU₂
  have h123 : IsPreconnected ((U₁ ∪ U₂) ∪ U₃) :=
    h12.union (2 - Complex.I) (Or.inl (by simp [U₁])) (by simp [U₃]) hU₃
  have h1234 : IsPreconnected (((U₁ ∪ U₂) ∪ U₃) ∪ U₄) :=
    h123.union (1 / 2 + Complex.I) (Or.inl (Or.inr (by simp [U₂]))) (by simp [U₄]; norm_num) hU₄
  have heq : (((U₁ ∪ U₂) ∪ U₃) ∪ U₄) = {s : ℂ | 0 < s.re} \ {1} := by
    ext s
    simp only [mem_union, Set.mem_sdiff, mem_ofPred_eq, Set.mem_singleton_iff, U₁, U₂, U₃, U₄]
    constructor
    · rintro (((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact ⟨by linarith, fun hs => by rw [hs] at h; norm_num at h⟩
      · exact ⟨h1, fun hs => by rw [hs] at h2; norm_num at h2⟩
      · exact ⟨h1, fun hs => by rw [hs] at h2; norm_num at h2⟩
      · exact ⟨h1, fun hs => by rw [hs] at h2; norm_num at h2⟩
    · rintro ⟨hre, hne⟩
      rcases lt_trichotomy s.re 1 with hlt | heq | hgt
      · exact Or.inr ⟨hre, hlt⟩
      · have him : s.im ≠ 0 := by
          intro h
          apply hne
          exact Complex.ext heq (by simpa using h)
        rcases lt_or_gt_of_ne him with hlt | hgt
        · exact Or.inl (Or.inr ⟨hre, hlt⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hre, hgt⟩))
      · exact Or.inl (Or.inl (Or.inl hgt))
  rwa [← heq]

theorem OMA.solution : type_of% @OMA.S_mo_140292.main := by
  intro s hs hne
  let U : Set ℂ := {w : ℂ | 0 < w.re} \ {1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hZ_diff : DifferentiableOn ℂ Z U := by
    intro w hw
    have hw_re : 0 < w.re := hw.1
    have hw_ne : w ≠ 1 := hw.2
    have h1 : DifferentiableAt ℂ (fun z : ℂ => z / (z - 1)) w :=
      differentiableAt_id.div (differentiableAt_id.sub (differentiableAt_const 1))
        (sub_ne_zero.mpr hw_ne)
    have h2 : DifferentiableAt ℂ
        (fun z : ℂ => ∫ x in Ioi (1 : ℝ), ((1 / 2 - F x : ℝ) : ℂ) / (x : ℂ) ^ (z + 1)) w := by
      have heq : (fun z : ℂ => ∫ x in Ioi (1 : ℝ), ((1 / 2 - F x : ℝ) : ℂ) / (x : ℂ) ^ (z + 1)) =
          fun z : ℂ => ∫ x in Ioi (1 : ℝ), ((1 / 2 - Int.fract x : ℝ) : ℂ) / (x : ℂ) ^ (z + 1) :=
        funext integral_F_eq_integral_fract
      rw [heq]
      exact differentiableAt_integral_fract hw_re
    have h3 : DifferentiableAt ℂ Z w :=
      (h1.sub (differentiableAt_const _)).add (differentiableAt_id.mul h2)
    exact h3.differentiableWithinAt
  have hZ_an : AnalyticOnNhd ℂ Z U := hZ_diff.analyticOnNhd hU_open
  have hζ_an : AnalyticOnNhd ℂ riemannZeta U :=
    analyticOn_riemannZeta.mono (fun _ hw => hw.2)
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hev : Z =ᶠ[𝓝 (2 : ℂ)] riemannZeta := by
    have hmem : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with w hw
    exact Z_eq_riemannZeta_of_one_lt_re hw
  exact hZ_an.eqOn_of_preconnected_of_eventuallyEq hζ_an
    isPreconnected_rightHalfPlane_diff_one h2U hev ⟨hs, hne⟩
