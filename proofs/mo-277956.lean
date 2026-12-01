import OMAStatements.S_mo_277956
import Mathlib

open OMA.S_mo_277956 MeasureTheory Set Filter Topology

private lemma integrableOn_expInt {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioi x) := by
  refine ((integrableOn_exp_neg_Ioi x).div_const x).mono' ?_ ?_
  · exact (ContinuousOn.aestronglyMeasurable
      (by
        intro t ht
        exact (Real.continuous_exp.comp continuous_neg).continuousWithinAt.div
          continuousWithinAt_id (ne_of_gt (lt_trans hx ht)))
      measurableSet_Ioi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans hx ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_nonneg _) ht0.le)]
    exact div_le_div_of_nonneg_left (Real.exp_nonneg _) hx ht.le

private lemma intervalIntegrable_expInt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t : ℝ => Real.exp (-t) / t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have ht0 : 0 < t := by
    rcases le_total a b with hab | hba
    · rw [Set.uIcc_of_le hab] at ht; linarith [ht.1]
    · rw [Set.uIcc_of_ge hba] at ht; linarith [ht.1]
  exact (Real.continuous_exp.comp continuous_neg).continuousWithinAt.div
    continuousWithinAt_id ht0.ne'

private lemma hasDerivAt_expInt {x : ℝ} (hx : 0 < x) :
    HasDerivAt expInt (-(Real.exp (-x) / x)) x := by
  have hmem : Ioo (x / 2) (x + 1) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have heq : expInt =ᶠ[𝓝 x]
      fun u => (∫ t in u..(x + 1), Real.exp (-t) / t) + expInt (x + 1) := by
    filter_upwards [hmem] with u hu
    have hu0 : 0 < u := by linarith [hu.1]
    exact (intervalIntegral.integral_interval_add_Ioi
      (integrableOn_expInt hu0) (integrableOn_expInt (by linarith))).symm
  have hderiv : HasDerivAt
      (fun u => (∫ t in u..(x + 1), Real.exp (-t) / t) + expInt (x + 1))
      (-(Real.exp (-x) / x)) x := by
    have hcont : ContinuousAt (fun t : ℝ => Real.exp (-t) / t) x :=
      (Real.continuous_exp.comp continuous_neg).continuousAt.div continuousAt_id hx.ne'
    have hmeas : StronglyMeasurableAtFilter (fun t : ℝ => Real.exp (-t) / t) (𝓝 x) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
        (fun t ht => (Real.continuous_exp.comp continuous_neg).continuousWithinAt.div
          continuousWithinAt_id (ne_of_gt ht))
        x hx
    exact (intervalIntegral.integral_hasDerivAt_left
      (intervalIntegrable_expInt hx (by linarith)) hmeas hcont).add_const _
  exact hderiv.congr_of_eventuallyEq heq

private lemma expInt_le_exp_div {x : ℝ} (hx : 0 < x) :
    expInt x ≤ Real.exp (-x) / x := by
  have hmono : expInt x ≤ ∫ t in Ioi x, Real.exp (-t) / x := by
    refine setIntegral_mono_on (integrableOn_expInt hx)
      ((integrableOn_exp_neg_Ioi x).div_const x) measurableSet_Ioi ?_
    intro t ht
    exact div_le_div_of_nonneg_left (Real.exp_nonneg _) hx ht.le
  calc expInt x ≤ ∫ t in Ioi x, Real.exp (-t) / x := hmono
    _ = (∫ t in Ioi x, Real.exp (-t)) / x := integral_div x _
    _ = Real.exp (-x) / x := by rw [integral_exp_neg_Ioi]

private lemma expInt_lt_exp_div {x : ℝ} (hx : 0 < x) :
    expInt x < Real.exp (-x) / x := by
  have hx1 : 0 < x + 1 := by linarith
  have hsplit : expInt x = (∫ t in x..(x + 1), Real.exp (-t) / t) + expInt (x + 1) :=
    (intervalIntegral.integral_interval_add_Ioi
      (integrableOn_expInt hx) (integrableOn_expInt hx1)).symm
  have h1 : ∫ t in x..(x + 1), Real.exp (-t) / t ≤ ∫ t in x..(x + 1), Real.exp (-t) / x := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_expInt hx hx1)
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t) / x).intervalIntegrable x (x + 1)) ?_
    intro t ht
    exact div_le_div_of_nonneg_left (Real.exp_nonneg _) hx ht.1
  have h1_eval : ∫ t in x..(x + 1), Real.exp (-t) / x =
      Real.exp (-x) / x - Real.exp (-(x + 1)) / x := by
    rw [intervalIntegral.integral_div]
    have hftc : ∫ t in x..(x + 1), Real.exp (-t) =
        (-Real.exp (-(x + 1))) - (-Real.exp (-x)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -Real.exp (-t)) ?_
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).intervalIntegrable x (x + 1))
      intro t _
      exact ((hasDerivAt_neg t).exp).fun_neg.congr_deriv (by ring)
    rw [hftc]
    ring
  have h2 : expInt (x + 1) ≤ Real.exp (-(x + 1)) / (x + 1) := expInt_le_exp_div hx1
  have h3 : Real.exp (-(x + 1)) / (x + 1) < Real.exp (-(x + 1)) / x :=
    div_lt_div_of_pos_left (Real.exp_pos _) hx (by linarith)
  linarith

private lemma strictAntiOn_exp_mul_expInt :
    StrictAntiOn (fun x => Real.exp x * expInt x) (Ioi 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
    (f' := fun x => Real.exp x * (expInt x - Real.exp (-x) / x)) ?_ ?_ ?_
  · intro x hx
    exact ((Real.hasDerivAt_exp x).mul (hasDerivAt_expInt hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hd := (Real.hasDerivAt_exp x).mul (hasDerivAt_expInt hx)
    have hsimp : Real.exp x * expInt x + Real.exp x * -(Real.exp (-x) / x) =
        Real.exp x * (expInt x - Real.exp (-x) / x) := by ring
    rw [hsimp] at hd
    exact hd.hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact mul_neg_of_pos_of_neg (Real.exp_pos x) (sub_neg.mpr (expInt_lt_exp_div hx))

-- Alternating Taylor bounds for exp (-t) on t ≥ 0
private noncomputable def expNegPoly (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-t) ^ k / (k.factorial : ℝ)

private lemma expNegPoly_zero_arg (n : ℕ) : expNegPoly n 0 = 1 := by
  unfold expNegPoly
  rw [Finset.sum_range_succ']
  simp

private lemma hasDerivAt_expNegPoly_succ (n : ℕ) (t : ℝ) :
    HasDerivAt (expNegPoly (n + 1)) (-(expNegPoly n t)) t := by
  have hfun : expNegPoly (n + 1) = fun u =>
      (∑ k ∈ Finset.range (n + 1), (-u) ^ (k + 1) / ((k + 1).factorial : ℝ)) + 1 := by
    ext u
    unfold expNegPoly
    rw [Finset.sum_range_succ']
    simp
  rw [hfun]
  have hsum : HasDerivAt
      (fun u => ∑ k ∈ Finset.range (n + 1), (-u) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (∑ k ∈ Finset.range (n + 1), -((-t) ^ k / (k.factorial : ℝ))) t := by
    refine HasDerivAt.fun_sum (fun k _ => ?_)
    have h1 : HasDerivAt (fun u : ℝ => (-u) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (-t) ^ k * (-1)) t := by
      simpa using ((hasDerivAt_neg t).fun_pow (k + 1))
    have h2 := h1.div_const ((k + 1).factorial : ℝ)
    refine h2.congr_deriv ?_
    rw [Nat.factorial_succ]
    push_cast
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp
  simpa [expNegPoly, Finset.sum_neg_distrib] using hsum.add_const (1 : ℝ)

private lemma expNegPoly_bounds (m : ℕ) :
    (∀ t ≥ 0, Real.exp (-t) ≤ expNegPoly (2 * m) t) ∧
    (∀ t ≥ 0, expNegPoly (2 * m + 1) t ≤ Real.exp (-t)) := by
  induction m with
  | zero =>
    constructor
    · intro t ht
      have h0 : expNegPoly (2 * 0) t = 1 := by
        unfold expNegPoly
        norm_num [Finset.sum_range_succ, Nat.factorial]
      rw [h0]
      exact Real.exp_le_one_iff.mpr (by linarith)
    · intro t ht
      have h1 : expNegPoly (2 * 0 + 1) t = 1 - t := by
        unfold expNegPoly
        norm_num [Finset.sum_range_succ, Nat.factorial]
        ring
      rw [h1]
      linarith [Real.add_one_le_exp (-t)]
  | succ m ih =>
    have h2 : ∀ t ≥ 0, Real.exp (-t) ≤ expNegPoly (2 * (m + 1)) t := by
      intro t ht
      have hmono : MonotoneOn (fun u => expNegPoly (2 * m + 2) u - Real.exp (-u)) (Ici 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          (f' := fun u => -(expNegPoly (2 * m + 1) u) - (-Real.exp (-u))) ?_ ?_ ?_
        · intro u _
          have hexp : HasDerivAt (fun v => Real.exp (-v)) (-Real.exp (-u)) u := by
            simpa using (hasDerivAt_neg u).exp
          exact ((hasDerivAt_expNegPoly_succ (2 * m + 1) u).fun_sub hexp).continuousAt.continuousWithinAt
        · intro u _
          have hexp : HasDerivAt (fun v => Real.exp (-v)) (-Real.exp (-u)) u := by
            simpa using (hasDerivAt_neg u).exp
          exact ((hasDerivAt_expNegPoly_succ (2 * m + 1) u).fun_sub hexp).hasDerivWithinAt
        · intro u hu
          rw [interior_Ici] at hu
          have := ih.2 u hu.le
          linarith
      have h0 : (0 : ℝ) ∈ Ici 0 := Set.mem_Ici.mpr le_rfl
      have hle := hmono h0 ht ht
      simp only [expNegPoly_zero_arg, neg_zero, Real.exp_zero, sub_self] at hle
      have heq : 2 * (m + 1) = 2 * m + 2 := by ring
      rw [heq]
      linarith
    refine ⟨h2, ?_⟩
    intro t ht
    have hmono : MonotoneOn (fun u => Real.exp (-u) - expNegPoly (2 * m + 3) u) (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (f' := fun u => (-Real.exp (-u)) - (-(expNegPoly (2 * m + 2) u))) ?_ ?_ ?_
      · intro u _
        have hexp : HasDerivAt (fun v => Real.exp (-v)) (-Real.exp (-u)) u := by
          simpa using (hasDerivAt_neg u).exp
        exact (hexp.fun_sub (hasDerivAt_expNegPoly_succ (2 * m + 2) u)).continuousAt.continuousWithinAt
      · intro u _
        have hexp : HasDerivAt (fun v => Real.exp (-v)) (-Real.exp (-u)) u := by
          simpa using (hasDerivAt_neg u).exp
        exact (hexp.fun_sub (hasDerivAt_expNegPoly_succ (2 * m + 2) u)).hasDerivWithinAt
      · intro u hu
        rw [interior_Ici] at hu
        have := h2 u hu.le
        have heq : 2 * (m + 1) = 2 * m + 2 := by ring
        rw [heq] at this
        linarith
    have h0 : (0 : ℝ) ∈ Ici 0 := Set.mem_Ici.mpr le_rfl
    have hle := hmono h0 ht ht
    simp only [expNegPoly_zero_arg, neg_zero, Real.exp_zero, sub_self] at hle
    have heq : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
    rw [heq]
    linarith

private noncomputable def expIntPoly (n : ℕ) (t : ℝ) : ℝ :=
  Real.log t + ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) * t ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))

private lemma hasDerivAt_expIntPoly (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (expIntPoly n) (expNegPoly n t / t) t := by
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
  have hsum : HasDerivAt
      (fun u => ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ (k + 1) * u ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      (∑ k ∈ Finset.range n, (-t) ^ (k + 1) / ((k + 1).factorial : ℝ) / t) t := by
    refine HasDerivAt.fun_sum (fun k _ => ?_)
    have h1 : HasDerivAt (fun u : ℝ => u ^ (k + 1)) ((k + 1 : ℕ) * t ^ k) t :=
      hasDerivAt_pow (k + 1) t
    have h2 := (h1.const_mul ((-1 : ℝ) ^ (k + 1))).div_const
      (((k : ℝ) + 1) * ((k + 1).factorial : ℝ))
    refine h2.congr_deriv ?_
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hkf : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have htne : t ≠ 0 := ht.ne'
    have hpow : (-t) ^ (k + 1) = (-1 : ℝ) ^ (k + 1) * t ^ (k + 1) := by
      rw [← mul_pow]; simp
    rw [hpow, pow_succ]
    push_cast
    field_simp
    ring
  have hadd := hlog.fun_add hsum
  refine hadd.congr_deriv ?_
  unfold expNegPoly
  rw [Finset.sum_range_succ', add_comm, add_div, Finset.sum_div]
  simp [one_div]

private lemma expInt_interval_bounds (m : ℕ) {x M : ℝ} (hx : 0 < x) (hxM : x ≤ M) :
    expIntPoly (2 * m + 1) M - expIntPoly (2 * m + 1) x ≤
      ∫ t in x..M, Real.exp (-t) / t ∧
    ∫ t in x..M, Real.exp (-t) / t ≤
      expIntPoly (2 * m) M - expIntPoly (2 * m) x := by
  have hM : 0 < M := lt_of_lt_of_le hx hxM
  have hint_poly : ∀ n, IntervalIntegrable (fun t => expNegPoly n t / t) volume x M := by
    intro n
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hxM] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
    refine ContinuousWithinAt.div ?_ continuousWithinAt_id ht0.ne'
    unfold expNegPoly
    exact (continuous_finsetSum _ fun k _ =>
      ((continuous_neg.pow k).div_const _)).continuousWithinAt
  have hftc : ∀ n, ∫ t in x..M, expNegPoly n t / t = expIntPoly n M - expIntPoly n x := by
    intro n
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (hint_poly n)
    intro t ht
    rw [Set.uIcc_of_le hxM] at ht
    exact hasDerivAt_expIntPoly n (lt_of_lt_of_le hx ht.1)
  constructor
  · rw [← hftc (2 * m + 1)]
    refine intervalIntegral.integral_mono_on hxM (hint_poly _) (intervalIntegrable_expInt hx hM) ?_
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
    exact div_le_div_of_nonneg_right ((expNegPoly_bounds m).2 t ht0.le) ht0.le
  · rw [← hftc (2 * m)]
    refine intervalIntegral.integral_mono_on hxM (intervalIntegrable_expInt hx hM) (hint_poly _) ?_
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
    exact div_le_div_of_nonneg_right ((expNegPoly_bounds m).1 t ht0.le) ht0.le

private lemma expInt_tail_lower {M : ℝ} (hM : 0 < M) :
    Real.exp (-M) * (1 / M - 1 / M ^ 2) ≤ expInt M := by
  let g : ℝ → ℝ := fun t => -Real.exp (-t) * (1 / t - 1 / t ^ 2)
  let g' : ℝ → ℝ := fun t => Real.exp (-t) / t - 2 * Real.exp (-t) / t ^ 3
  have hderiv : ∀ t ∈ Ici M, HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hM ht
    have h1 : HasDerivAt (fun u => -Real.exp (-u)) (Real.exp (-t)) t := by
      simpa using ((hasDerivAt_neg t).exp).fun_neg
    have h2 : HasDerivAt (fun u => 1 / u - 1 / u ^ 2) (-(1 / t ^ 2) + 2 / t ^ 3) t := by
      have ha : HasDerivAt (fun u : ℝ => 1 / u) (-(t ^ 2)⁻¹) t := by
        simpa [one_div] using hasDerivAt_inv ht0.ne'
      have hb : HasDerivAt (fun u : ℝ => 1 / u ^ 2) (-(2 * t) / (t ^ 2) ^ 2) t := by
        have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        simpa [one_div] using hsq.fun_inv (pow_ne_zero 2 ht0.ne')
      have hsub := ha.fun_sub hb
      refine hsub.congr_deriv ?_
      field_simp [ht0.ne']
      ring
    have hmul := h1.fun_mul h2
    refine hmul.congr_deriv ?_
    dsimp only [g']
    field_simp [ht0.ne']
    ring
  have hint_g' : IntegrableOn g' (Ioi M) := by
    refine (integrableOn_expInt hM).sub ?_
    refine ((integrableOn_exp_neg_Ioi M).const_mul (2 / M ^ 3)).mono' ?_ ?_
    · exact ContinuousOn.aestronglyMeasurable
        (fun t ht =>
          (continuousWithinAt_const.mul (Real.continuous_exp.comp continuous_neg).continuousWithinAt).div
            (continuousWithinAt_id.pow 3) (pow_ne_zero 3 (lt_trans hM ht).ne'))
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans hM ht
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc 2 * Real.exp (-t) / t ^ 3
          ≤ 2 * Real.exp (-t) / M ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ hM.le ht.le 3)
        _ = 2 / M ^ 3 * Real.exp (-t) := by ring
  have htend : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -Real.exp (-t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.neg)
    have h2 : Tendsto (fun t : ℝ => 1 / t - 1 / t ^ 2) atTop (𝓝 0) := by
      have ha : Tendsto (fun t : ℝ => (1 : ℝ) / t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hb : Tendsto (fun t : ℝ => (1 : ℝ) / t ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
      simpa using ha.sub hb
    simpa [g] using h1.mul h2
  have hval : ∫ t in Ioi M, g' t = 0 - g M :=
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_g' htend
  have hle : ∫ t in Ioi M, g' t ≤ expInt M := by
    refine setIntegral_mono_on hint_g' (integrableOn_expInt hM) measurableSet_Ioi ?_
    intro t ht
    have ht0 : 0 < t := lt_trans hM ht
    dsimp only [g']
    have hpos : 0 ≤ 2 * Real.exp (-t) / t ^ 3 := by positivity
    linarith
  rw [hval] at hle
  dsimp only [g] at hle
  linarith

private lemma log_one_sub_bounds {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    -y - y ^ 2 / 2 - y ^ 3 / 3 - y ^ 4 / 4 - y ^ 5 / (5 * (1 - y)) ≤ Real.log (1 - y) ∧
    Real.log (1 - y) ≤ -y - y ^ 2 / 2 - y ^ 3 / 3 - y ^ 4 / 4 := by
  have hd_base : ∀ u ∈ Ico (0 : ℝ) 1,
      HasDerivAt (fun v => Real.log (1 - v) + v + v ^ 2 / 2 + v ^ 3 / 3 + v ^ 4 / 4)
        (-1 / (1 - u) + 1 + u + u ^ 2 + u ^ 3) u := by
    intro u hu
    have hu1 : 1 - u ≠ 0 := by linarith [hu.2]
    have h1 : HasDerivAt (fun v => Real.log (1 - v)) (-1 / (1 - u)) u :=
      (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).log hu1).congr_deriv
        (by dsimp [id]; ring)
    have h2 := (((h1.fun_add (hasDerivAt_id u)).fun_add
      ((hasDerivAt_pow 2 u).div_const 2)).fun_add
      ((hasDerivAt_pow 3 u).div_const 3)).fun_add
      ((hasDerivAt_pow 4 u).div_const 4)
    exact h2.congr_deriv (by ring)
  constructor
  · have hd_full : ∀ u ∈ Ico (0 : ℝ) 1,
        HasDerivAt
          (fun v => Real.log (1 - v) + v + v ^ 2 / 2 + v ^ 3 / 3 + v ^ 4 / 4 + v ^ 5 / (5 * (1 - v)))
          ((-1 / (1 - u) + 1 + u + u ^ 2 + u ^ 3) +
            (5 * u ^ 4 * (5 * (1 - u)) - u ^ 5 * (-5)) / (5 * (1 - u)) ^ 2) u := by
      intro u hu
      have hu1 : 0 < 1 - u := by linarith [hu.2]
      have ha : HasDerivAt (fun v : ℝ => v ^ 5) (5 * u ^ 4) u := by
        simpa using hasDerivAt_pow 5 u
      have hb : HasDerivAt (fun v : ℝ => 5 * (1 - v)) (-5) u :=
        (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).const_mul 5).congr_deriv (by ring)
      exact (hd_base u hu).fun_add (ha.fun_div hb (by positivity))
    have hmono : MonotoneOn
        (fun u => Real.log (1 - u) + u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 + u ^ 5 / (5 * (1 - u)))
        (Ico 0 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
        (f' := fun u => (-1 / (1 - u) + 1 + u + u ^ 2 + u ^ 3) +
          (5 * u ^ 4 * (5 * (1 - u)) - u ^ 5 * -5) / (5 * (1 - u)) ^ 2) ?_ ?_ ?_
      · intro u hu
        exact (hd_full u hu).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Ico] at hu
        exact (hd_full u ⟨hu.1.le, hu.2⟩).hasDerivWithinAt
      · intro u hu
        rw [interior_Ico] at hu
        have hu0 : 0 < u := hu.1
        have hu1 : 0 < 1 - u := by linarith [hu.2]
        have hcalc : (-1 / (1 - u) + 1 + u + u ^ 2 + u ^ 3) +
            (5 * u ^ 4 * (5 * (1 - u)) - u ^ 5 * -5) / (5 * (1 - u)) ^ 2 =
            u ^ 5 / (5 * (1 - u) ^ 2) := by
          field_simp [hu1.ne']
          ring
        rw [hcalc]
        positivity
    have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨hy0, hy1⟩ hy0
    simp only [sub_zero, Real.log_one, zero_add] at hle
    norm_num at hle
    linarith
  · have hanti : AntitoneOn
        (fun u => Real.log (1 - u) + u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4)
        (Ico 0 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 1)
        (f' := fun u => -1 / (1 - u) + 1 + u + u ^ 2 + u ^ 3) ?_ ?_ ?_
      · intro u hu
        exact (hd_base u hu).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Ico] at hu
        exact (hd_base u ⟨hu.1.le, hu.2⟩).hasDerivWithinAt
      · intro u hu
        rw [interior_Ico] at hu
        have hu1 : 0 < 1 - u := by linarith [hu.2]
        have hcalc : -1 / (1 - u) + 1 + u + u ^ 2 + u ^ 3 = -(u ^ 4 / (1 - u)) := by
          field_simp [hu1.ne']
          ring
        rw [hcalc]
        have hpos : 0 ≤ u ^ 4 / (1 - u) := by positivity
        linarith
    have hle := hanti ⟨le_rfl, by norm_num⟩ ⟨hy0, hy1⟩ hy0
    simp only [sub_zero, Real.log_one, zero_add] at hle
    norm_num at hle
    linarith

private lemma expInt_43_gt_exp : Real.exp (-(43 / 100 : ℝ)) < expInt (43 / 100) := by
  have hx : (0 : ℝ) < 43 / 100 := by norm_num
  have hM : (0 : ℝ) < 3 := by norm_num
  have hsplit : expInt (43 / 100) =
      (∫ t in (43 / 100 : ℝ)..3, Real.exp (-t) / t) + expInt 3 :=
    (intervalIntegral.integral_interval_add_Ioi
      (integrableOn_expInt hx) (integrableOn_expInt hM)).symm
  have hint := (expInt_interval_bounds 4 hx (by norm_num : (43 / 100 : ℝ) ≤ 3)).1
  have htail := expInt_tail_lower hM
  have hexp3_eq : Real.exp (-3 : ℝ) = (Real.exp (-1)) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hexp3_L : (0.36787944116 : ℝ) ^ 3 < Real.exp (-3 : ℝ) := by
    rw [hexp3_eq]
    exact pow_lt_pow_left₀ Real.exp_neg_one_gt_d9 (by norm_num) (by norm_num)
  have hlog_eq : Real.log (3 : ℝ) - Real.log (43 / 100 : ℝ) =
      3 * Real.log 2 + Real.log (1 - 11 / 86 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    have h1 : (3 : ℝ) / (43 / 100) = 2 ^ 3 * (1 - 11 / 86) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hlog1 := (log_one_sub_bounds (y := 11 / 86) (by norm_num) (by norm_num)).1
  have hlog2 := Real.log_two_gt_d9
  have hexp_x := (expNegPoly_bounds 3).1 (43 / 100) (by norm_num)
  have hpoly_val :
      (∑ k ∈ Finset.range 9,
        (-1 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))) -
      (∑ k ∈ Finset.range 9,
        (-1 : ℝ) ^ (k + 1) * (43 / 100 : ℝ) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))) -
      expNegPoly 6 (43 / 100) +
      (3 * (0.6931471803 : ℝ) +
        (-(11 / 86 : ℝ) - (11 / 86) ^ 2 / 2 - (11 / 86) ^ 3 / 3 -
          (11 / 86) ^ 4 / 4 - (11 / 86) ^ 5 / (5 * (1 - 11 / 86)))) +
      (0.36787944116 : ℝ) ^ 3 * (1 / 3 - 1 / 3 ^ 2) > 0 := by
    unfold expNegPoly
    norm_num [Finset.sum_range_succ, Nat.factorial]
  unfold expIntPoly at hint
  norm_num at hint hexp_x
  nlinarith

private lemma expInt_44_lt_exp : expInt (44 / 100) < Real.exp (-(44 / 100 : ℝ)) := by
  have hx : (0 : ℝ) < 44 / 100 := by norm_num
  have hM : (0 : ℝ) < 3 := by norm_num
  have hsplit : expInt (44 / 100) =
      (∫ t in (44 / 100 : ℝ)..3, Real.exp (-t) / t) + expInt 3 :=
    (intervalIntegral.integral_interval_add_Ioi
      (integrableOn_expInt hx) (integrableOn_expInt hM)).symm
  have hint := (expInt_interval_bounds 5 hx (by norm_num : (44 / 100 : ℝ) ≤ 3)).2
  have htail := expInt_le_exp_div hM
  have hexp3_eq : Real.exp (-3 : ℝ) = (Real.exp (-1)) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hexp3_U : Real.exp (-3 : ℝ) < (0.3678794412 : ℝ) ^ 3 := by
    rw [hexp3_eq]
    exact pow_lt_pow_left₀ Real.exp_neg_one_lt_d9 (Real.exp_nonneg _) (by norm_num)
  have hlog_eq : Real.log (3 : ℝ) - Real.log (44 / 100 : ℝ) =
      3 * Real.log 2 + Real.log (1 - 13 / 88 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    have h1 : (3 : ℝ) / (44 / 100) = 2 ^ 3 * (1 - 13 / 88) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hlog1 := (log_one_sub_bounds (y := 13 / 88) (by norm_num) (by norm_num)).2
  have hlog2 := Real.log_two_lt_d9
  have hexp_x := (expNegPoly_bounds 2).2 (44 / 100) (by norm_num)
  have hpoly_val :
      (∑ k ∈ Finset.range 10,
        (-1 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))) -
      (∑ k ∈ Finset.range 10,
        (-1 : ℝ) ^ (k + 1) * (44 / 100 : ℝ) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))) -
      expNegPoly 5 (44 / 100) +
      (3 * (0.6931471808 : ℝ) +
        (-(13 / 88 : ℝ) - (13 / 88) ^ 2 / 2 - (13 / 88) ^ 3 / 3 - (13 / 88) ^ 4 / 4)) +
      (0.3678794412 : ℝ) ^ 3 / 3 < 0 := by
    unfold expNegPoly
    norm_num [Finset.sum_range_succ, Nat.factorial]
  unfold expIntPoly at hint
  norm_num at hint hexp_x
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_277956.main := by
  have hcont : ContinuousOn (fun x => expInt x - Real.exp (-x)) (Icc (43 / 100) (44 / 100)) := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    exact ((hasDerivAt_expInt hx0).continuousAt.sub
      (Real.continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Icc (expInt (44 / 100) - Real.exp (-(44 / 100)))
      (expInt (43 / 100) - Real.exp (-(43 / 100))) := by
    constructor
    · linarith [expInt_44_lt_exp]
    · linarith [expInt_43_gt_exp]
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc' (by norm_num) hcont h0_mem
  have hx₀_eq' : expInt x₀ = Real.exp (-x₀) := sub_eq_zero.mp hx₀_eq
  have hx₀_gt : (43 / 100 : ℝ) < x₀ := by
    rcases lt_or_eq_of_le hx₀_mem.1 with h | h
    · exact h
    · exfalso; rw [← h] at hx₀_eq'; linarith [expInt_43_gt_exp]
  have hx₀_lt : x₀ < (44 / 100 : ℝ) := by
    rcases lt_or_eq_of_le hx₀_mem.2 with h | h
    · exact h
    · exfalso; rw [h] at hx₀_eq'; linarith [expInt_44_lt_exp]
  have hx₀_pos : 0 < x₀ := by linarith
  have hroot_iff : ∀ x : ℝ, 0 < x → (expInt x = Real.exp (-x) ↔ x = x₀) := by
    intro x hx
    constructor
    · intro heq
      have hval : Real.exp x * expInt x = Real.exp x₀ * expInt x₀ := by
        rw [heq, hx₀_eq', ← Real.exp_add, ← Real.exp_add]
        simp
      exact strictAntiOn_exp_mul_expInt.injOn hx hx₀_pos hval
    · rintro rfl; exact hx₀_eq'
  have hderiv_mul : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t => t * expInt t) (expInt x - Real.exp (-x)) x := by
    intro x hx
    have h := (hasDerivAt_id x).fun_mul (hasDerivAt_expInt hx)
    refine h.congr_deriv ?_
    dsimp only [id]
    field_simp [hx.ne']
    ring
  have hmono_left : StrictMonoOn (fun t => t * expInt t) (Ioc 0 x₀) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 0 x₀)
      (f' := fun x => expInt x - Real.exp (-x)) ?_ ?_ ?_
    · intro x hx
      exact (hderiv_mul x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hderiv_mul x hx.1).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hgt := strictAntiOn_exp_mul_expInt hx.1 hx₀_pos hx.2
      dsimp only at hgt
      rw [hx₀_eq', ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hgt
      have h1 : Real.exp (-x) < expInt x := by
        have := mul_lt_mul_of_pos_left hgt (Real.exp_pos (-x))
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at this
        exact this
      linarith
  have hanti_right : StrictAntiOn (fun t => t * expInt t) (Ici x₀) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici x₀)
      (f' := fun x => expInt x - Real.exp (-x)) ?_ ?_ ?_
    · intro x hx
      exact (hderiv_mul x (lt_of_lt_of_le hx₀_pos hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hderiv_mul x (lt_trans hx₀_pos hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hlt := strictAntiOn_exp_mul_expInt hx₀_pos (lt_trans hx₀_pos hx) hx
      dsimp only at hlt
      rw [hx₀_eq', ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hlt
      have h1 : expInt x < Real.exp (-x) := by
        have := mul_lt_mul_of_pos_left hlt (Real.exp_pos (-x))
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at this
        exact this
      linarith
  refine ⟨x₀, hx₀_pos, hroot_iff, ?_, hx₀_gt, hx₀_lt⟩
  intro x hx hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmono_left ⟨hx, hlt.le⟩ ⟨hx₀_pos, le_rfl⟩ hlt
  · exact hanti_right (Set.mem_Ici.mpr le_rfl) hgt.le hgt
