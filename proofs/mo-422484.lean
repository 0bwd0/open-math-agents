import OMAStatements.S_mo_422484

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory NNReal RealInnerProductSpace

namespace OMA.S_mo_422484

private noncomputable def eps : ℝ := 1 / 10000

private noncomputable def w (x : ℝ) : ℝ :=
  Real.exp (x ^ 2 / 2 - eps * x ^ 4 / 4)

private noncomputable def v0 : ℝ≥0 := ⟨1 / 4, by norm_num⟩

private lemma v0_ne : v0 ≠ 0 := by
  intro h
  have h0 : (v0 : ℝ) = 0 := congrArg NNReal.toReal h
  have h1 : (v0 : ℝ) = 1 / 4 := rfl
  linarith

private lemma w_pos (x : ℝ) : 0 < w x := Real.exp_pos _

private lemma w_even (x : ℝ) : w (-x) = w x := by
  unfold w
  congr 1
  ring

private lemma w_le_exp (x : ℝ) :
    w x ≤ Real.exp (9 / (4 * eps)) * Real.exp (-x ^ 2) := by
  unfold w
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have heps : eps ≠ 0 := by unfold eps; norm_num
  have hsq : 0 ≤ eps / 4 * (x ^ 2 - 3 / eps) ^ 2 := by
    have : 0 ≤ eps / 4 := by unfold eps; norm_num
    exact mul_nonneg this (sq_nonneg _)
  have hid : 9 / (4 * eps) + -x ^ 2 - (x ^ 2 / 2 - eps * x ^ 4 / 4) =
      eps / 4 * (x ^ 2 - 3 / eps) ^ 2 := by
    field_simp
    ring
  linarith

private lemma integrable_abs_pow_mul_exp_neg (n : ℕ) :
    Integrable (fun x : ℝ => |x| ^ n * Real.exp (-x ^ 2)) volume := by
  have hbase : Integrable (fun x : ℝ => (Nat.factorial n : ℝ) * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine Integrable.mono' hbase ?_ ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : |x| ^ n / (Nat.factorial n : ℝ) ≤ Real.exp |x| := by
      simpa using Real.pow_div_factorial_le_exp |x| (abs_nonneg x) n
    have h2 : |x| ^ n ≤ (Nat.factorial n : ℝ) * Real.exp |x| := by
      rw [mul_comm]
      exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp h1
    have h3 : |x| ≤ 1 + x ^ 2 / 2 := by
      nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    have h4 : Real.exp |x| ≤ Real.exp 1 * Real.exp (x ^ 2 / 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc |x| ^ n * Real.exp (-x ^ 2)
        ≤ (Nat.factorial n : ℝ) * (Real.exp 1 * Real.exp (x ^ 2 / 2)) * Real.exp (-x ^ 2) := by
          gcongr
          exact h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
      _ = (Nat.factorial n : ℝ) * Real.exp 1 * (Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2)) := by
          ring
      _ = (Nat.factorial n : ℝ) * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
          rw [← Real.exp_add]
          congr 2
          ring_nf

private lemma integrable_abs_pow_mul_w (n : ℕ) :
    Integrable (fun x : ℝ => |x| ^ n * w x) volume := by
  refine Integrable.mono' ((integrable_abs_pow_mul_exp_neg n).const_mul (Real.exp (9 / (4 * eps)))) ?_ ?_
  · exact Continuous.aestronglyMeasurable (by unfold w; fun_prop)
  · filter_upwards with x
    rw [Real.norm_of_nonneg (by exact mul_nonneg (by positivity) (w_pos x).le)]
    calc |x| ^ n * w x
        ≤ |x| ^ n * (Real.exp (9 / (4 * eps)) * Real.exp (-x ^ 2)) :=
          mul_le_mul_of_nonneg_left (w_le_exp x) (by positivity)
      _ = Real.exp (9 / (4 * eps)) * (|x| ^ n * Real.exp (-x ^ 2)) := by ring

private lemma w_integrable : Integrable w volume := by
  simpa using integrable_abs_pow_mul_w 0

private lemma integral_pos_of_pos {f : ℝ → ℝ} (hfint : Integrable f volume) (hfpos : ∀ x, 0 < f x) :
    0 < ∫ x, f x := by
  refine lt_of_le_of_ne (integral_nonneg fun x => (hfpos x).le) ?_
  intro h0
  have hae : f =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => (hfpos x).le) hfint).mp h0.symm
  have hfalse : ∀ᵐ x ∂(volume : Measure ℝ), False := hae.mono fun x hx => (hfpos x).ne' hx
  have h00 : (volume : Measure ℝ) Set.univ = 0 := by
    simpa [ae_iff] using hfalse
  simp at h00

private noncomputable def Z : ℝ := ∫ x, w x

private lemma Z_pos : 0 < Z :=
  integral_pos_of_pos w_integrable w_pos

private noncomputable def p (x : ℝ) : ℝ := Z⁻¹ * w x

private lemma p_pos (x : ℝ) : 0 < p x :=
  mul_pos (inv_pos.mpr Z_pos) (w_pos x)

private lemma p_even (x : ℝ) : p (-x) = p x := by
  simp [p, w_even]

private lemma integrable_abs_pow_mul_p (n : ℕ) :
    Integrable (fun x : ℝ => |x| ^ n * p x) volume := by
  refine ((integrable_abs_pow_mul_w n).const_mul Z⁻¹).congr (Filter.Eventually.of_forall fun x => ?_)
  simp [p]
  ring

private lemma p_integrable : Integrable p volume :=
  w_integrable.const_mul Z⁻¹

private lemma isProb_density_p : IsProbabilityMeasure (density volume p) := by
  constructor
  rw [density, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal p_integrable (Filter.Eventually.of_forall fun x => (p_pos x).le)]
  have hint : ∫ x, p x = 1 := by
    change ∫ x, Z⁻¹ * w x = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ Z_pos.ne'
  rw [hint, ENNReal.ofReal_one]

private noncomputable def gConst : ℝ := (Real.sqrt (2 * Real.pi * (1 / 4 : ℝ)))⁻¹

private lemma gConst_pos : 0 < gConst := by
  unfold gConst
  positivity

private noncomputable def g (x : ℝ) : ℝ := gaussianPDFReal 0 v0 x

private lemma g_eq (x : ℝ) : g x = gConst * Real.exp (-2 * x ^ 2) := by
  unfold g gaussianPDFReal gConst
  have hv : (v0 : ℝ) = 1 / 4 := rfl
  rw [hv]
  simp only [sub_zero]
  congr 2
  norm_num
  ring

private lemma g_pos (x : ℝ) : 0 < g x := by
  rw [g_eq]
  exact mul_pos gConst_pos (Real.exp_pos _)

private lemma g_even (x : ℝ) : g (-x) = g x := by
  simp [g_eq]

private lemma g_le_gConst (x : ℝ) : g x ≤ gConst := by
  rw [g_eq]
  have h1 : Real.exp (-2 * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  simpa using mul_le_mul_of_nonneg_left h1 gConst_pos.le

private lemma hasDerivAt_g (x : ℝ) : HasDerivAt g (-4 * x * g x) x := by
  have heq : g = fun t => gConst * Real.exp (-2 * t ^ 2) := funext g_eq
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ => -2 * t ^ 2) (-4 * x) x :=
    ((hasDerivAt_pow 2 x).const_mul (-2 : ℝ)).congr_deriv (by ring)
  exact (h1.exp.const_mul gConst).congr_deriv (by ring)

private lemma hasDerivAt_g' (x : ℝ) :
    HasDerivAt (fun t => -4 * t * g t) ((16 * x ^ 2 - 4) * g x) x := by
  have h1 : HasDerivAt (fun t : ℝ => -4 * t) (-4) x :=
    ((hasDerivAt_id x).const_mul (-4 : ℝ)).congr_deriv (by ring)
  exact (h1.mul (hasDerivAt_g x)).congr_deriv (by ring)

private noncomputable def q (y : ℝ) : ℝ := ∫ x, p x * g (y - x)

private noncomputable def q' (y : ℝ) : ℝ := ∫ x, p x * (-4 * (y - x) * g (y - x))

private noncomputable def q'' (y : ℝ) : ℝ := ∫ x, p x * ((16 * (y - x) ^ 2 - 4) * g (y - x))

private lemma g_continuous : Continuous g := by
  have : g = fun t => gConst * Real.exp (-2 * t ^ 2) := funext g_eq
  rw [this]
  fun_prop

private lemma p_continuous : Continuous p := by
  unfold p w
  fun_prop

private lemma q_integrable (y : ℝ) : Integrable (fun x => p x * g (y - x)) volume := by
  refine Integrable.mono' (p_integrable.const_mul gConst) ?_ ?_
  · exact Continuous.aestronglyMeasurable (p_continuous.mul (g_continuous.comp (continuous_const.sub continuous_id)))
  · filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (p_pos x).le (g_pos _).le)]
    calc p x * g (y - x) ≤ p x * gConst := mul_le_mul_of_nonneg_left (g_le_gConst _) (p_pos x).le
      _ = gConst * p x := mul_comm _ _

private lemma q_pos (y : ℝ) : 0 < q y :=
  integral_pos_of_pos (q_integrable y) (fun x => mul_pos (p_pos x) (g_pos _))

private lemma integrable_abs_mul_p : Integrable (fun x : ℝ => |x| * p x) volume := by
  simpa using integrable_abs_pow_mul_p 1

private lemma q'_integrand_cont (y : ℝ) :
    Continuous (fun x => p x * (-4 * (y - x) * g (y - x))) :=
  p_continuous.mul ((continuous_const.mul (continuous_const.sub continuous_id)).mul
    (g_continuous.comp (continuous_const.sub continuous_id)))

private lemma q''_integrand_cont (y : ℝ) :
    Continuous (fun x => p x * ((16 * (y - x) ^ 2 - 4) * g (y - x))) :=
  p_continuous.mul (((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).sub continuous_const).mul
    (g_continuous.comp (continuous_const.sub continuous_id)))

private lemma q_hasDerivAt (y₀ : ℝ) : HasDerivAt q (q' y₀) y₀ := by
  let bound : ℝ → ℝ := fun x => 4 * gConst * ((|y₀| + 1) * p x + |x| * p x)
  have hbound : Integrable bound volume :=
    ((p_integrable.const_mul (|y₀| + 1)).add integrable_abs_mul_p).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y x => p x * g (y - x))
    (F' := fun y x => p x * (-4 * (y - x) * g (y - x)))
    (Metric.ball_mem_nhds y₀ one_pos)
    (Filter.Eventually.of_forall fun y => (q_integrable y).aestronglyMeasurable)
    (q_integrable y₀)
    (q'_integrand_cont y₀).aestronglyMeasurable
    ?_ hbound ?_).2
  · filter_upwards with x
    intro y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (p_pos x)]
    have hyx : |y - x| ≤ |y₀| + 1 + |x| := by
      have hy' : |y - y₀| < 1 := by simpa [Real.dist_eq] using hy
      calc |y - x| = |(y - y₀) + (y₀ - x)| := by ring_nf
        _ ≤ |y - y₀| + |y₀ - x| := abs_add_le _ _
        _ ≤ 1 + (|y₀| + |x|) := add_le_add hy'.le (abs_sub _ _)
        _ = |y₀| + 1 + |x| := by ring
    have hp0 := (p_pos x).le
    have hg0 := (g_pos (y - x)).le
    have hgc := g_le_gConst (y - x)
    calc p x * |-4 * (y - x) * g (y - x)|
        = p x * (4 * |y - x| * g (y - x)) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_pos (g_pos _)]
      _ ≤ p x * (4 * (|y₀| + 1 + |x|) * gConst) := by gcongr
      _ = bound x := by unfold bound; ring
  · filter_upwards with x
    intro y _
    have hsub : HasDerivAt (fun t => t - x) 1 y := (hasDerivAt_id y).sub_const x
    have hc := (hasDerivAt_g (y - x)).comp y hsub
    simpa [mul_assoc] using hc.const_mul (p x)

private lemma q'_hasDerivAt (y₀ : ℝ) : HasDerivAt q' (q'' y₀) y₀ := by
  let bound : ℝ → ℝ := fun x =>
    gConst * ((16 * (|y₀| + 1) ^ 2 + 4) * p x + 32 * (|y₀| + 1) * (|x| * p x) + 16 * (|x| ^ 2 * p x))
  have hbound : Integrable bound volume := by
    have h0 := p_integrable.const_mul (16 * (|y₀| + 1) ^ 2 + 4)
    have h1 := integrable_abs_mul_p.const_mul (32 * (|y₀| + 1))
    have h2 := (integrable_abs_pow_mul_p 2).const_mul 16
    exact ((h0.add h1).add h2).const_mul gConst
  have hq'int : Integrable (fun x => p x * (-4 * (y₀ - x) * g (y₀ - x))) volume := by
    refine Integrable.mono'
      (((p_integrable.const_mul (|y₀| + 1)).add integrable_abs_mul_p).const_mul (4 * gConst))
      (q'_integrand_cont y₀).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (p_pos x), abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (g_pos _)]
    have hyx : |y₀ - x| ≤ |y₀| + 1 + |x| := by
      calc |y₀ - x| ≤ |y₀| + |x| := abs_sub _ _
        _ ≤ |y₀| + 1 + |x| := by linarith
    have hp0 := (p_pos x).le
    have hg0 := (g_pos (y₀ - x)).le
    have hgc := g_le_gConst (y₀ - x)
    calc p x * (4 * |y₀ - x| * g (y₀ - x))
        ≤ p x * (4 * (|y₀| + 1 + |x|) * gConst) := by gcongr
      _ = 4 * gConst * ((|y₀| + 1) * p x + |x| * p x) := by ring
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y x => p x * (-4 * (y - x) * g (y - x)))
    (F' := fun y x => p x * ((16 * (y - x) ^ 2 - 4) * g (y - x)))
    (Metric.ball_mem_nhds y₀ one_pos)
    (Filter.Eventually.of_forall fun y => (q'_integrand_cont y).aestronglyMeasurable)
    hq'int
    (q''_integrand_cont y₀).aestronglyMeasurable
    ?_ hbound ?_).2
  · filter_upwards with x
    intro y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (p_pos x), abs_mul, abs_of_pos (g_pos _)]
    have hyx : |y - x| ≤ |y₀| + 1 + |x| := by
      have hy' : |y - y₀| < 1 := by simpa [Real.dist_eq] using hy
      calc |y - x| = |(y - y₀) + (y₀ - x)| := by ring_nf
        _ ≤ |y - y₀| + |y₀ - x| := abs_add_le _ _
        _ ≤ 1 + (|y₀| + |x|) := add_le_add hy'.le (abs_sub _ _)
        _ = |y₀| + 1 + |x| := by ring
    have hpoly : |16 * (y - x) ^ 2 - 4| ≤ 16 * (|y₀| + 1 + |x|) ^ 2 + 4 := by
      calc |16 * (y - x) ^ 2 - 4| ≤ |16 * (y - x) ^ 2| + |4| := abs_sub _ _
        _ = 16 * |y - x| ^ 2 + 4 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_pow,
            abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ ≤ 16 * (|y₀| + 1 + |x|) ^ 2 + 4 := by gcongr
    have hp0 := (p_pos x).le
    have hg0 := (g_pos (y - x)).le
    have hgc := g_le_gConst (y - x)
    calc p x * (|16 * (y - x) ^ 2 - 4| * g (y - x))
        ≤ p x * ((16 * (|y₀| + 1 + |x|) ^ 2 + 4) * gConst) := by gcongr
      _ = bound x := by unfold bound; ring
  · filter_upwards with x
    intro y _
    have hsub : HasDerivAt (fun t => t - x) 1 y := (hasDerivAt_id y).sub_const x
    have hc := (hasDerivAt_g' (y - x)).comp y hsub
    simpa [mul_assoc] using hc.const_mul (p x)

private lemma q''_continuous : Continuous q'' := by
  unfold q''
  rw [continuous_iff_continuousAt]
  intro y₀
  let bound : ℝ → ℝ := fun x =>
    gConst * ((16 * (|y₀| + 1) ^ 2 + 4) * p x + 32 * (|y₀| + 1) * (|x| * p x) + 16 * (|x| ^ 2 * p x))
  have hbound : Integrable bound volume := by
    have h0 := p_integrable.const_mul (16 * (|y₀| + 1) ^ 2 + 4)
    have h1 := integrable_abs_mul_p.const_mul (32 * (|y₀| + 1))
    have h2 := (integrable_abs_pow_mul_p 2).const_mul 16
    exact ((h0.add h1).add h2).const_mul gConst
  refine continuousAt_of_dominated
    (F := fun y x => p x * ((16 * (y - x) ^ 2 - 4) * g (y - x)))
    (Filter.Eventually.of_forall fun y => (q''_integrand_cont y).aestronglyMeasurable)
    ?_ hbound ?_
  · filter_upwards [Metric.ball_mem_nhds y₀ one_pos] with y hy
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (p_pos x), abs_mul, abs_of_pos (g_pos _)]
    have hyx : |y - x| ≤ |y₀| + 1 + |x| := by
      have hy' : |y - y₀| < 1 := by simpa [Real.dist_eq] using hy
      calc |y - x| = |(y - y₀) + (y₀ - x)| := by ring_nf
        _ ≤ |y - y₀| + |y₀ - x| := abs_add_le _ _
        _ ≤ 1 + (|y₀| + |x|) := add_le_add hy'.le (abs_sub _ _)
        _ = |y₀| + 1 + |x| := by ring
    have hpoly : |16 * (y - x) ^ 2 - 4| ≤ 16 * (|y₀| + 1 + |x|) ^ 2 + 4 := by
      calc |16 * (y - x) ^ 2 - 4| ≤ |16 * (y - x) ^ 2| + |4| := abs_sub _ _
        _ = 16 * |y - x| ^ 2 + 4 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_pow,
            abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ ≤ 16 * (|y₀| + 1 + |x|) ^ 2 + 4 := by gcongr
    have hp0 := (p_pos x).le
    have hg0 := (g_pos (y - x)).le
    have hgc := g_le_gConst (y - x)
    calc p x * (|16 * (y - x) ^ 2 - 4| * g (y - x))
        ≤ p x * ((16 * (|y₀| + 1 + |x|) ^ 2 + 4) * gConst) := by gcongr
      _ = bound x := by unfold bound; ring
  · filter_upwards with x
    exact continuousAt_const.mul
      ((((continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).pow 2)).sub continuousAt_const)).mul
        (g_continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const)))

private lemma contDiff_two_of_hasDerivAt {f f' f'' : ℝ → ℝ}
    (hf' : ∀ x, HasDerivAt f (f' x) x) (hf'' : ∀ x, HasDerivAt f' (f'' x) x)
    (hc : Continuous f'') : ContDiff ℝ 2 f := by
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hf' x).differentiableAt, fun h => by simp at h, ?_⟩
  have hdeq : deriv f = f' := funext fun x => (hf' x).deriv
  rw [hdeq, show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hf'' x).differentiableAt, fun h => by simp at h, ?_⟩
  have hdeq2 : deriv f' = f'' := funext fun x => (hf'' x).deriv
  rw [hdeq2, contDiff_zero]
  exact hc

private lemma iteratedFDeriv_two_real {f f' f'' : ℝ → ℝ}
    (hf' : ∀ x, HasDerivAt f (f' x) x) (hf'' : ∀ x, HasDerivAt f' (f'' x) x) (x u : ℝ) :
    iteratedFDeriv ℝ 2 f x (fun _ => u) = u ^ 2 * f'' x := by
  have h1 : (fun _ : Fin 2 => u) = fun i => u • (1 : ℝ) := by ext; simp
  rw [h1, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, Fin.prod_univ_two]
  rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_succ, iteratedDeriv_one]
  have hdeq : deriv f = f' := funext fun y => (hf' y).deriv
  rw [hdeq, (hf'' x).deriv]
  ring

private lemma density_q_eq_conv :
    density volume q = density volume p ∗ gaussianReal 0 v0 := by
  haveI : IsProbabilityMeasure (density volume p) := isProb_density_p
  ext s hs
  rw [density, withDensity_apply _ hs]
  rw [Measure.conv, Measure.map_apply (by fun_prop : Measurable (fun x : ℝ × ℝ => x.1 + x.2)) hs]
  rw [Measure.prod_apply ((by fun_prop : Measurable (fun x : ℝ × ℝ => x.1 + x.2)) hs)]
  have hg_pdf : gaussianReal 0 v0 = volume.withDensity (gaussianPDF 0 v0) :=
    gaussianReal_of_var_ne_zero 0 v0_ne
  have hg_meas : Measurable (gaussianPDF 0 v0) := measurable_gaussianPDF 0 v0
  have hstep1 : ∀ x : ℝ,
      gaussianReal 0 v0 (Prod.mk x ⁻¹' ((fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' s)) =
        ∫⁻ y, s.indicator 1 y * ENNReal.ofReal (g (y - x)) ∂volume := by
    intro x
    have hpre : Prod.mk x ⁻¹' ((fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' s) = (fun y => x + y) ⁻¹' s := rfl
    rw [hpre, hg_pdf, withDensity_apply _ (hs.preimage (measurable_const_add x))]
    rw [← lintegral_indicator (hs.preimage (measurable_const_add x))]
    have hind : ∀ y, ((fun y => x + y) ⁻¹' s).indicator (gaussianPDF 0 v0) y =
        s.indicator 1 (x + y) * ENNReal.ofReal (g y) := by
      intro y
      have hpdf : gaussianPDF 0 v0 y = ENNReal.ofReal (g y) := rfl
      by_cases hy : x + y ∈ s
      · simp [hy, hpdf]
      · simp [hy]
    simp_rw [hind]
    simpa [add_sub_cancel_left] using
      lintegral_add_left_eq_self (fun y => s.indicator 1 y * ENNReal.ofReal (g (y - x))) x
  simp_rw [hstep1]
  have hp_meas : Measurable (fun x => ENNReal.ofReal (p x)) := p_continuous.measurable.ennreal_ofReal
  have hinner_meas : Measurable (fun x => ∫⁻ y, s.indicator 1 y * ENNReal.ofReal (g (y - x)) ∂volume) :=
    (((measurable_const.indicator hs).comp measurable_snd).mul
      ((g_continuous.comp (continuous_snd.sub continuous_fst)).measurable.ennreal_ofReal)).lintegral_prod_right'
  rw [density, lintegral_withDensity_eq_lintegral_mul _ hp_meas hinner_meas]
  have hf_meas : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (p z.1) * (s.indicator 1 z.2 * ENNReal.ofReal (g (z.2 - z.1)))) :=
    (p_continuous.comp continuous_fst).measurable.ennreal_ofReal.mul
      (((measurable_const.indicator hs).comp measurable_snd).mul
        ((g_continuous.comp (continuous_snd.sub continuous_fst)).measurable.ennreal_ofReal))
  have hconst : ∀ x : ℝ, ENNReal.ofReal (p x) *
      (∫⁻ y, s.indicator 1 y * ENNReal.ofReal (g (y - x)) ∂volume) =
      ∫⁻ y, ENNReal.ofReal (p x) * (s.indicator 1 y * ENNReal.ofReal (g (y - x))) ∂volume := by
    intro x
    exact (lintegral_const_mul _ ((measurable_const.indicator hs).mul
      (g_continuous.measurable.comp (measurable_id.sub_const x)).ennreal_ofReal)).symm
  dsimp only [Pi.mul_apply]
  rw [lintegral_congr fun x => hconst x]
  rw [lintegral_lintegral_swap hf_meas.aemeasurable]
  rw [← lintegral_indicator hs]
  congr 1
  ext y
  by_cases hy : y ∈ s
  · simp only [Set.indicator_of_mem hy, Pi.one_apply, one_mul]
    have hprod : ∀ x, ENNReal.ofReal (p x) * ENNReal.ofReal (g (y - x)) =
        ENNReal.ofReal (p x * g (y - x)) := fun x =>
      (ENNReal.ofReal_mul (p_pos x).le).symm
    simp_rw [hprod]
    rw [← ofReal_integral_eq_lintegral_ofReal (q_integrable y)
      (Filter.Eventually.of_forall fun x => mul_nonneg (p_pos x).le (g_pos _).le)]
    rfl
  · simp [hy]

private lemma tendsto_x_mul_exp_neg :
    Filter.Tendsto (fun x : ℝ => -(1 / 3 : ℝ) * x * Real.exp (-(3 / 2 : ℝ) * x ^ 2))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun x : ℝ => -(1 / 3 : ℝ) * x * Real.exp (-(3 / 2 : ℝ) * x ^ 2))
      Filter.atBot (nhds 0) := by
  have hbound : ∀ x : ℝ, |-(1 / 3 : ℝ) * x * Real.exp (-(3 / 2 : ℝ) * x ^ 2)| ≤
      (1 / 3 : ℝ) * Real.exp 1 * Real.exp (-x ^ 2) := by
    intro x
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
      abs_of_pos (Real.exp_pos _)]
    have h1 : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
    have h2 : |x| ≤ 1 + x ^ 2 / 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    have h3 : Real.exp |x| ≤ Real.exp 1 * Real.exp (x ^ 2 / 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (1 / 3 : ℝ) * |x| * Real.exp (-(3 / 2 : ℝ) * x ^ 2)
        ≤ (1 / 3 : ℝ) * (Real.exp 1 * Real.exp (x ^ 2 / 2)) * Real.exp (-(3 / 2 : ℝ) * x ^ 2) := by
          gcongr
          exact h1.trans h3
      _ = (1 / 3 : ℝ) * Real.exp 1 * Real.exp (-x ^ 2) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add,
            show x ^ 2 / 2 + -(3 / 2) * x ^ 2 = -x ^ 2 by ring, ← mul_assoc]
  have ht_top : Filter.Tendsto (fun x : ℝ => (1 / 3 : ℝ) * Real.exp 1 * Real.exp (-x ^ 2))
      Filter.atTop (nhds 0) := by
    have : Filter.Tendsto (fun x : ℝ => -x ^ 2) Filter.atTop Filter.atBot := by
      rw [Filter.tendsto_atBot]
      intro b
      rw [Filter.eventually_atTop]
      refine ⟨max (-b) 1, fun x hx => ?_⟩
      have h1 : -b ≤ x := (le_max_left _ _).trans hx
      have h2 : 1 ≤ x := (le_max_right _ _).trans hx
      nlinarith
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul ((1 / 3 : ℝ) * Real.exp 1)
  have ht_bot : Filter.Tendsto (fun x : ℝ => (1 / 3 : ℝ) * Real.exp 1 * Real.exp (-x ^ 2))
      Filter.atBot (nhds 0) := by
    have : Filter.Tendsto (fun x : ℝ => -x ^ 2) Filter.atBot Filter.atBot := by
      rw [Filter.tendsto_atBot]
      intro b
      rw [Filter.eventually_atBot]
      refine ⟨min b (-1), fun x hx => ?_⟩
      have h1 : x ≤ b := hx.trans (min_le_left _ _)
      have h2 : x ≤ -1 := hx.trans (min_le_right _ _)
      nlinarith
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul ((1 / 3 : ℝ) * Real.exp 1)
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ht_top (fun _ => norm_nonneg _) hbound),
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ht_bot (fun _ => norm_nonneg _) hbound)⟩

private lemma integral_sq_exp_three_halves :
    ∫ x : ℝ, x ^ 2 * Real.exp (-(3 / 2 : ℝ) * x ^ 2) =
      (1 / 3 : ℝ) * ∫ x : ℝ, Real.exp (-(3 / 2 : ℝ) * x ^ 2) := by
  let F : ℝ → ℝ := fun x => -(1 / 3 : ℝ) * x * Real.exp (-(3 / 2 : ℝ) * x ^ 2)
  let f : ℝ → ℝ := fun x =>
    x ^ 2 * Real.exp (-(3 / 2 : ℝ) * x ^ 2) - (1 / 3 : ℝ) * Real.exp (-(3 / 2 : ℝ) * x ^ 2)
  have hF : ∀ x, HasDerivAt F (f x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -(1 / 3 : ℝ) * t) (-(1 / 3 : ℝ)) x :=
      ((hasDerivAt_id x).const_mul (-(1 / 3 : ℝ))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(3 / 2 : ℝ) * t ^ 2))
        (-3 * x * Real.exp (-(3 / 2 : ℝ) * x ^ 2)) x := by
      have hsq : HasDerivAt (fun t : ℝ => -(3 / 2 : ℝ) * t ^ 2) (-3 * x) x :=
        ((hasDerivAt_pow 2 x).const_mul (-(3 / 2 : ℝ))).congr_deriv (by ring)
      exact hsq.exp.congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by simp [f]; ring)
  have hf_int1 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-(3 / 2 : ℝ) * x ^ 2)) volume := by
    refine Integrable.mono' (integrable_abs_pow_mul_exp_neg 2)
      (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity), ← sq_abs]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])) (sq_nonneg _)
  have hf_int2 : Integrable (fun x : ℝ => (1 / 3 : ℝ) * Real.exp (-(3 / 2 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 3 / 2)).const_mul _
  have hint := integral_of_hasDerivAt_of_tendsto hF (hf_int1.sub hf_int2)
    tendsto_x_mul_exp_neg.2 tendsto_x_mul_exp_neg.1
  rw [sub_self, integral_sub hf_int1 hf_int2, integral_const_mul] at hint
  linarith

private lemma q'_zero : q' 0 = 0 := by
  unfold q'
  have heq : (fun x => p (-x) * (-4 * (0 - -x) * g (0 - -x))) =
      fun x => -(p x * (-4 * (0 - x) * g (0 - x))) := by
    ext x
    rw [p_even]
    have hg1 : g (0 - -x) = g (0 - x) := by
      have : 0 - -x = -(0 - x) := by ring
      rw [this, g_even]
    rw [hg1]
    ring
  have h1 : (∫ x, p x * (-4 * (0 - x) * g (0 - x))) =
      -(∫ x, p x * (-4 * (0 - x) * g (0 - x))) := by
    calc (∫ x, p x * (-4 * (0 - x) * g (0 - x)))
        = ∫ x, p (-x) * (-4 * (0 - -x) * g (0 - -x)) := (integral_neg_eq_self _ _).symm
      _ = ∫ x, -(p x * (-4 * (0 - x) * g (0 - x))) := by rw [heq]
      _ = -(∫ x, p x * (-4 * (0 - x) * g (0 - x))) := integral_neg _
  linarith

private lemma key_ratio_ineq :
    5 * (∫ x : ℝ, Real.exp (-(3 / 2 : ℝ) * x ^ 2 - eps * x ^ 4 / 4)) <
      16 * (∫ x : ℝ, x ^ 2 * Real.exp (-(3 / 2 : ℝ) * x ^ 2 - eps * x ^ 4 / 4)) := by
  let k : ℝ → ℝ := fun x => Real.exp (-(3 / 2 : ℝ) * x ^ 2 - eps * x ^ 4 / 4)
  have hk_le : ∀ x : ℝ, k x ≤ Real.exp (-(3 / 2 : ℝ) * x ^ 2) := by
    intro x
    apply Real.exp_le_exp.mpr
    have : 0 ≤ eps * x ^ 4 / 4 := by unfold eps; positivity
    linarith
  have hk_int : Integrable k volume := by
    refine Integrable.mono' (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 3 / 2))
      (Continuous.aestronglyMeasurable (by unfold k; fun_prop))
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hk_le x
  have hI0_le : ∫ x, k x ≤ ∫ x : ℝ, Real.exp (-(3 / 2 : ℝ) * x ^ 2) :=
    integral_mono hk_int (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 3 / 2)) hk_le
  have hk_ge : ∀ x : ℝ, x ^ 2 * (1 - eps * x ^ 4 / 4) * Real.exp (-(3 / 2 : ℝ) * x ^ 2) ≤
      x ^ 2 * k x := by
    intro x
    have hexp : 1 - eps * x ^ 4 / 4 ≤ Real.exp (-eps * x ^ 4 / 4) := by
      linarith [Real.add_one_le_exp (-eps * x ^ 4 / 4)]
    have hmul : (1 - eps * x ^ 4 / 4) * Real.exp (-(3 / 2 : ℝ) * x ^ 2) ≤ k x := by
      calc (1 - eps * x ^ 4 / 4) * Real.exp (-(3 / 2 : ℝ) * x ^ 2)
          ≤ Real.exp (-eps * x ^ 4 / 4) * Real.exp (-(3 / 2 : ℝ) * x ^ 2) :=
            mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
        _ = k x := by rw [← Real.exp_add]; congr 1; ring
    calc x ^ 2 * (1 - eps * x ^ 4 / 4) * Real.exp (-(3 / 2 : ℝ) * x ^ 2)
        = x ^ 2 * ((1 - eps * x ^ 4 / 4) * Real.exp (-(3 / 2 : ℝ) * x ^ 2)) := by ring
      _ ≤ x ^ 2 * k x := mul_le_mul_of_nonneg_left hmul (sq_nonneg x)
  have hx2k_int : Integrable (fun x : ℝ => x ^ 2 * k x) volume := by
    refine Integrable.mono' (integrable_abs_pow_mul_exp_neg 2)
      (Continuous.aestronglyMeasurable (by unfold k; fun_prop))
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    calc x ^ 2 * k x ≤ x ^ 2 * Real.exp (-(3 / 2 : ℝ) * x ^ 2) :=
          mul_le_mul_of_nonneg_left (hk_le x) (sq_nonneg x)
      _ = |x| ^ 2 * Real.exp (-(3 / 2 : ℝ) * x ^ 2) := by rw [sq_abs]
      _ ≤ |x| ^ 2 * Real.exp (-x ^ 2) := by gcongr; nlinarith [sq_nonneg x]
  have hx2_int : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-(3 / 2 : ℝ) * x ^ 2)) volume := by
    refine Integrable.mono' (integrable_abs_pow_mul_exp_neg 2)
      (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity), ← sq_abs]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])) (sq_nonneg _)
  have hx6_int : Integrable (fun x : ℝ => x ^ 6 * Real.exp (-(3 / 2 : ℝ) * x ^ 2)) volume := by
    refine Integrable.mono' (integrable_abs_pow_mul_exp_neg 6)
      (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have : x ^ 6 = |x| ^ 6 := by
      have : x ^ 6 = (x ^ 2) ^ 3 := by ring
      rw [this, ← sq_abs, ← pow_mul]
    rw [this]
    gcongr; nlinarith [sq_nonneg x]
  have hlower_int : Integrable (fun x : ℝ => x ^ 2 * (1 - eps * x ^ 4 / 4) * Real.exp (-(3 / 2 : ℝ) * x ^ 2)) volume := by
    have heq : (fun x : ℝ => x ^ 2 * (1 - eps * x ^ 4 / 4) * Real.exp (-(3 / 2 : ℝ) * x ^ 2)) =
        fun x => x ^ 2 * Real.exp (-(3 / 2 : ℝ) * x ^ 2) -
          (eps / 4) * (x ^ 6 * Real.exp (-(3 / 2 : ℝ) * x ^ 2)) := by
      ext x; ring
    rw [heq]
    exact hx2_int.sub (hx6_int.const_mul _)
  have hI2_ge : (∫ x : ℝ, x ^ 2 * Real.exp (-(3 / 2 : ℝ) * x ^ 2)) -
      (eps / 4) * (∫ x : ℝ, x ^ 6 * Real.exp (-(3 / 2 : ℝ) * x ^ 2)) ≤ ∫ x, x ^ 2 * k x := by
    have h1 := integral_mono hlower_int hx2k_int hk_ge
    have heq : (fun x : ℝ => x ^ 2 * (1 - eps * x ^ 4 / 4) * Real.exp (-(3 / 2 : ℝ) * x ^ 2)) =
        fun x => x ^ 2 * Real.exp (-(3 / 2 : ℝ) * x ^ 2) -
          (eps / 4) * (x ^ 6 * Real.exp (-(3 / 2 : ℝ) * x ^ 2)) := by
      ext x; ring
    rw [heq, integral_sub hx2_int (hx6_int.const_mul _), integral_const_mul] at h1
    exact h1
  have hx6_le : ∀ x : ℝ, x ^ 6 * Real.exp (-(3 / 2 : ℝ) * x ^ 2) ≤ 48 * Real.exp (-x ^ 2) := by
    intro x
    have h1 : (x ^ 2 / 2) ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp (x ^ 2 / 2) :=
      Real.pow_div_factorial_le_exp (x ^ 2 / 2) (by positivity) 3
    have h2 : x ^ 6 ≤ 48 * Real.exp (x ^ 2 / 2) := by
      have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      linarith [show (x ^ 2 / 2) ^ 3 = x ^ 6 / 8 by ring]
    calc x ^ 6 * Real.exp (-(3 / 2 : ℝ) * x ^ 2)
        ≤ (48 * Real.exp (x ^ 2 / 2)) * Real.exp (-(3 / 2 : ℝ) * x ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = 48 * Real.exp (-x ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring_nf
  have hx6_int_le : ∫ x : ℝ, x ^ 6 * Real.exp (-(3 / 2 : ℝ) * x ^ 2) ≤
      48 * ∫ x : ℝ, Real.exp (-x ^ 2) := by
    rw [← integral_const_mul]
    have h48 : Integrable (fun x : ℝ => 48 * Real.exp (-x ^ 2)) volume := by
      simpa using (integrable_exp_neg_mul_sq one_pos).const_mul 48
    exact integral_mono hx6_int h48 hx6_le
  have hgauss1 : ∫ x : ℝ, Real.exp (-x ^ 2) = Real.sqrt Real.pi := by
    simpa using integral_gaussian 1
  have hgauss32 : ∫ x : ℝ, Real.exp (-(3 / 2 : ℝ) * x ^ 2) = Real.sqrt (Real.pi / (3 / 2)) := by
    simpa using integral_gaussian (3 / 2 : ℝ)
  have hsqrt_le : Real.sqrt Real.pi ≤ 2 * Real.sqrt (Real.pi / (3 / 2)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    linarith [Real.pi_pos]
  have hJ0_pos : 0 < ∫ x : ℝ, Real.exp (-(3 / 2 : ℝ) * x ^ 2) := by
    rw [hgauss32]; positivity
  have h6_bound : ∫ x : ℝ, x ^ 6 * Real.exp (-(3 / 2 : ℝ) * x ^ 2) ≤
      96 * ∫ x : ℝ, Real.exp (-(3 / 2 : ℝ) * x ^ 2) := by
    calc ∫ x : ℝ, x ^ 6 * Real.exp (-(3 / 2 : ℝ) * x ^ 2)
        ≤ 48 * Real.sqrt Real.pi := by rwa [← hgauss1]
      _ ≤ 48 * (2 * Real.sqrt (Real.pi / (3 / 2))) := by linarith
      _ = 96 * ∫ x : ℝ, Real.exp (-(3 / 2 : ℝ) * x ^ 2) := by rw [hgauss32]; ring
  rw [integral_sq_exp_three_halves] at hI2_ge
  have heps : eps = 1 / 10000 := rfl
  nlinarith

end OMA.S_mo_422484

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422484.main) := by
  intro h
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := -(ContinuousLinearMap.mul ℝ ℝ)
  have hL_symm : ∀ u v : ℝ, L u v = L v u := fun u v => by
    simp [L, mul_comm]
  have hL_neg : ∃ u : ℝ, L u u < 0 := ⟨1, by simp [L]⟩
  have hcov : ∀ u : ℝ, u ≠ 0 → 0 < covarianceBilin (gaussianReal 0 OMA.S_mo_422484.v0) u u := by
    intro u hu
    have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 OMA.S_mo_422484.v0) := memLp_id_gaussianReal 2
    have h11 : covarianceBilin (gaussianReal 0 OMA.S_mo_422484.v0) 1 1 = (OMA.S_mo_422484.v0 : ℝ) := by
      rw [covarianceBilin_apply_eq_cov hmem]
      have heq : (fun x : ℝ => inner ℝ (1 : ℝ) x) = id := by ext x; simp
      rw [heq, covariance_self hmem.aemeasurable, variance_id_gaussianReal]
    have hbilin : covarianceBilin (gaussianReal 0 OMA.S_mo_422484.v0) u u =
        u * u * covarianceBilin (gaussianReal 0 OMA.S_mo_422484.v0) 1 1 := by
      have h1 : (covarianceBilin (gaussianReal 0 OMA.S_mo_422484.v0)) (u • (1 : ℝ)) =
          u • (covarianceBilin (gaussianReal 0 OMA.S_mo_422484.v0)) (1 : ℝ) := map_smul _ u 1
      conv_lhs => rw [show u = u • (1 : ℝ) by simp, h1, ContinuousLinearMap.smul_apply, map_smul]
      simp only [smul_eq_mul, mul_assoc]
    rw [hbilin, h11]
    have hv_pos : (0 : ℝ) < (OMA.S_mo_422484.v0 : ℝ) := by change (0 : ℝ) < 1 / 4; norm_num
    have hu2 : 0 < u * u := mul_self_pos.mpr hu
    nlinarith
  have hp_cd : ContDiff ℝ 2 OMA.S_mo_422484.p := by
    unfold OMA.S_mo_422484.p OMA.S_mo_422484.w
    fun_prop
  have hlogp_d1 : ∀ x : ℝ, HasDerivAt (fun y => Real.log (OMA.S_mo_422484.p y))
      (x - OMA.S_mo_422484.eps * x ^ 3) x := by
    intro x
    have heq : (fun y => Real.log (OMA.S_mo_422484.p y)) =
        fun y => Real.log OMA.S_mo_422484.Z⁻¹ + (y ^ 2 / 2 - OMA.S_mo_422484.eps * y ^ 4 / 4) := by
      ext y
      simp only [OMA.S_mo_422484.p, OMA.S_mo_422484.w]
      rw [Real.log_mul (inv_ne_zero OMA.S_mo_422484.Z_pos.ne') (Real.exp_ne_zero _), Real.log_exp]
    rw [heq]
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2 - OMA.S_mo_422484.eps * y ^ 4 / 4)
        (x - OMA.S_mo_422484.eps * x ^ 3) x := by
      have ha : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      have hb : HasDerivAt (fun y : ℝ => OMA.S_mo_422484.eps * y ^ 4 / 4)
          (OMA.S_mo_422484.eps * x ^ 3) x :=
        (((hasDerivAt_pow 4 x).const_mul OMA.S_mo_422484.eps).div_const 4).congr_deriv (by ring)
      exact (ha.sub hb).congr_deriv (by ring)
    exact (h2.const_add (Real.log OMA.S_mo_422484.Z⁻¹)).congr_deriv (by ring)
  have hlogp_d2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y - OMA.S_mo_422484.eps * y ^ 3)
      (1 - 3 * OMA.S_mo_422484.eps * x ^ 2) x := by
    intro x
    have ha := hasDerivAt_id x
    have hb := (hasDerivAt_pow 3 x).const_mul OMA.S_mo_422484.eps
    exact (ha.sub hb).congr_deriv (by ring)
  have hcurv_p : ∀ x u : ℝ, OMA.S_mo_422484.curvature OMA.S_mo_422484.p x u =
      -(u ^ 2 * (1 - 3 * OMA.S_mo_422484.eps * x ^ 2)) := by
    intro x u
    unfold OMA.S_mo_422484.curvature
    rw [OMA.S_mo_422484.iteratedFDeriv_two_real hlogp_d1 hlogp_d2 x u]
  have hp_neg : ∃ x u : ℝ, OMA.S_mo_422484.curvature OMA.S_mo_422484.p x u < 0 :=
    ⟨0, 1, by rw [hcurv_p]; norm_num⟩
  have hp_lb : ∀ x u : ℝ, L u u ≤ OMA.S_mo_422484.curvature OMA.S_mo_422484.p x u := by
    intro x u
    rw [hcurv_p, show L u u = -(u ^ 2) by simp [L, sq]]
    have hnonneg : 0 ≤ 3 * OMA.S_mo_422484.eps * x ^ 2 * u ^ 2 := by
      unfold OMA.S_mo_422484.eps; positivity
    have hdiff : -(u ^ 2 * (1 - 3 * OMA.S_mo_422484.eps * x ^ 2)) - -(u ^ 2) =
        3 * OMA.S_mo_422484.eps * x ^ 2 * u ^ 2 := by ring
    linarith
  have hq_cd : ContDiff ℝ 2 OMA.S_mo_422484.q :=
    OMA.S_mo_422484.contDiff_two_of_hasDerivAt OMA.S_mo_422484.q_hasDerivAt
      OMA.S_mo_422484.q'_hasDerivAt OMA.S_mo_422484.q''_continuous
  have hmain := h ℝ volume (gaussianReal 0 OMA.S_mo_422484.v0) OMA.S_mo_422484.p OMA.S_mo_422484.q L
    inferInstance inferInstance integral_id_gaussianReal hcov hL_symm hL_neg
    hp_cd OMA.S_mo_422484.p_pos OMA.S_mo_422484.isProb_density_p hp_neg hp_lb
    hq_cd OMA.S_mo_422484.q_pos OMA.S_mo_422484.density_q_eq_conv 0 1
  have hlogq_d1 : ∀ y : ℝ, HasDerivAt (fun t => Real.log (OMA.S_mo_422484.q t))
      (OMA.S_mo_422484.q' y / OMA.S_mo_422484.q y) y := fun y =>
    (OMA.S_mo_422484.q_hasDerivAt y).log (OMA.S_mo_422484.q_pos y).ne'
  have hlogq_d2 : ∀ y : ℝ, HasDerivAt (fun t => OMA.S_mo_422484.q' t / OMA.S_mo_422484.q t)
      ((OMA.S_mo_422484.q'' y * OMA.S_mo_422484.q y - OMA.S_mo_422484.q' y ^ 2) /
        OMA.S_mo_422484.q y ^ 2) y := fun y =>
    ((OMA.S_mo_422484.q'_hasDerivAt y).div (OMA.S_mo_422484.q_hasDerivAt y)
      (OMA.S_mo_422484.q_pos y).ne').congr_deriv (by ring)
  have hcurv_q0 : OMA.S_mo_422484.curvature OMA.S_mo_422484.q 0 1 =
      -(OMA.S_mo_422484.q'' 0 / OMA.S_mo_422484.q 0) := by
    unfold OMA.S_mo_422484.curvature
    rw [OMA.S_mo_422484.iteratedFDeriv_two_real hlogq_d1 hlogq_d2 0 1, OMA.S_mo_422484.q'_zero]
    have hq0 : OMA.S_mo_422484.q 0 ≠ 0 := (OMA.S_mo_422484.q_pos 0).ne'
    field_simp [hq0]
    ring
  rw [hcurv_q0] at hmain
  have hL11 : L 1 1 = -1 := by simp [L]
  rw [hL11] at hmain
  have hq0_eq : OMA.S_mo_422484.q 0 = OMA.S_mo_422484.Z⁻¹ * OMA.S_mo_422484.gConst *
      ∫ x : ℝ, Real.exp (-(3 / 2 : ℝ) * x ^ 2 - OMA.S_mo_422484.eps * x ^ 4 / 4) := by
    unfold OMA.S_mo_422484.q
    rw [← integral_const_mul]
    congr 1
    ext x
    rw [OMA.S_mo_422484.p, OMA.S_mo_422484.w, show (0 : ℝ) - x = -x by ring,
      OMA.S_mo_422484.g_even, OMA.S_mo_422484.g_eq]
    have hexp : Real.exp (x ^ 2 / 2 - OMA.S_mo_422484.eps * x ^ 4 / 4) * Real.exp (-2 * x ^ 2) =
        Real.exp (-(3 / 2 : ℝ) * x ^ 2 - OMA.S_mo_422484.eps * x ^ 4 / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    calc OMA.S_mo_422484.Z⁻¹ * Real.exp (x ^ 2 / 2 - OMA.S_mo_422484.eps * x ^ 4 / 4) *
          (OMA.S_mo_422484.gConst * Real.exp (-2 * x ^ 2))
        = OMA.S_mo_422484.Z⁻¹ * OMA.S_mo_422484.gConst *
            (Real.exp (x ^ 2 / 2 - OMA.S_mo_422484.eps * x ^ 4 / 4) * Real.exp (-2 * x ^ 2)) := by
          ring
      _ = _ := by rw [hexp]
  have hq''0_eq : OMA.S_mo_422484.q'' 0 = OMA.S_mo_422484.Z⁻¹ * OMA.S_mo_422484.gConst *
      (16 * (∫ x : ℝ, x ^ 2 * Real.exp (-(3 / 2 : ℝ) * x ^ 2 - OMA.S_mo_422484.eps * x ^ 4 / 4)) -
        4 * (∫ x : ℝ, Real.exp (-(3 / 2 : ℝ) * x ^ 2 - OMA.S_mo_422484.eps * x ^ 4 / 4))) := by
    unfold OMA.S_mo_422484.q''
    have h1 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-(3 / 2 : ℝ) * x ^ 2 - OMA.S_mo_422484.eps * x ^ 4 / 4)) volume := by
      refine Integrable.mono' (OMA.S_mo_422484.integrable_abs_pow_mul_exp_neg 2)
        (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity), ← sq_abs]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have hpos : 0 ≤ OMA.S_mo_422484.eps * x ^ 4 / 4 := by unfold OMA.S_mo_422484.eps; positivity
        nlinarith [sq_nonneg x])) (sq_nonneg _)
    have h2 : Integrable (fun x : ℝ => Real.exp (-(3 / 2 : ℝ) * x ^ 2 - OMA.S_mo_422484.eps * x ^ 4 / 4)) volume := by
      refine Integrable.mono' (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 3 / 2))
        (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have : 0 ≤ OMA.S_mo_422484.eps * x ^ 4 / 4 := by unfold OMA.S_mo_422484.eps; positivity
      linarith
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (h1.const_mul 16) (h2.const_mul 4),
      ← integral_const_mul]
    congr 1
    ext x
    rw [OMA.S_mo_422484.p, OMA.S_mo_422484.w, show (0 : ℝ) - x = -x by ring,
      OMA.S_mo_422484.g_even, OMA.S_mo_422484.g_eq]
    have hexp : Real.exp (x ^ 2 / 2 - OMA.S_mo_422484.eps * x ^ 4 / 4) * Real.exp (-2 * x ^ 2) =
        Real.exp (-(3 / 2 : ℝ) * x ^ 2 - OMA.S_mo_422484.eps * x ^ 4 / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    calc OMA.S_mo_422484.Z⁻¹ * Real.exp (x ^ 2 / 2 - OMA.S_mo_422484.eps * x ^ 4 / 4) *
          ((16 * (-x) ^ 2 - 4) * (OMA.S_mo_422484.gConst * Real.exp (-2 * x ^ 2)))
        = OMA.S_mo_422484.Z⁻¹ * OMA.S_mo_422484.gConst * ((16 * x ^ 2 - 4) *
            (Real.exp (x ^ 2 / 2 - OMA.S_mo_422484.eps * x ^ 4 / 4) * Real.exp (-2 * x ^ 2))) := by
          ring
      _ = OMA.S_mo_422484.Z⁻¹ * OMA.S_mo_422484.gConst *
            (16 * (x ^ 2 * Real.exp (-(3 / 2 : ℝ) * x ^ 2 - OMA.S_mo_422484.eps * x ^ 4 / 4)) -
              4 * Real.exp (-(3 / 2 : ℝ) * x ^ 2 - OMA.S_mo_422484.eps * x ^ 4 / 4)) := by
          rw [hexp]; ring
  have hq0_pos : 0 < OMA.S_mo_422484.q 0 := OMA.S_mo_422484.q_pos 0
  have hc_pos : 0 < OMA.S_mo_422484.Z⁻¹ * OMA.S_mo_422484.gConst :=
    mul_pos (inv_pos.mpr OMA.S_mo_422484.Z_pos) OMA.S_mo_422484.gConst_pos
  have h1 : OMA.S_mo_422484.q'' 0 ≤ OMA.S_mo_422484.q 0 := by
    have := mul_le_mul_of_nonneg_right hmain hq0_pos.le
    rw [neg_mul, neg_mul, div_mul_cancel₀ _ hq0_pos.ne'] at this
    linarith
  rw [hq0_eq, hq''0_eq] at h1
  have h2 := le_of_mul_le_mul_left h1 hc_pos
  linarith [OMA.S_mo_422484.key_ratio_ineq]
