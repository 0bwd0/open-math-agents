import OMAStatements.S_mo_181400
import Mathlib

open OMA.S_mo_181400 MeasureTheory Set Filter Topology
open scoped ENNReal

namespace OMA_mo_181400_Proof

abbrev E := lp (fun _ : ℕ => ℝ) 2

private noncomputable def e (n : ℕ) : E :=
  lp.single (E := fun _ : ℕ => ℝ) 2 n (1 : ℝ)

private lemma norm_e (n : ℕ) : ‖e n‖ = 1 := by
  simp [e, lp.norm_single]

private lemma inner_e (n : ℕ) (x : E) : inner ℝ (e n) x = x n := by
  simp [e, lp.inner_single_left]

private lemma inner_e_e (m n : ℕ) : inner ℝ (e m) (e n) = if m = n then 1 else 0 := by
  rw [inner_e]
  by_cases h : m = n
  · subst h
    simp [e]
  · simp [e, h]

private lemma summable_geom_inv4 : Summable (fun n : ℕ => (4 : ℝ)⁻¹ ^ n) :=
  summable_geometric_of_lt_one (by positivity) (by norm_num)

private lemma summable_geom_inv8 : Summable (fun n : ℕ => (8 : ℝ)⁻¹ ^ n) :=
  summable_geometric_of_lt_one (by positivity) (by norm_num)

private lemma summable_geom_inv16 : Summable (fun n : ℕ => (16 : ℝ)⁻¹ ^ n) :=
  summable_geometric_of_lt_one (by positivity) (by norm_num)

private lemma summable_diag_term (x : E) :
    Summable (fun n : ℕ => ((4 : ℝ)⁻¹ ^ n * x n) • e n) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => (4 : ℝ)⁻¹ ^ n * ‖x‖)
    (summable_geom_inv4.mul_right ‖x‖) ?_
  intro n
  rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ n)]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) x n) (by positivity)

private noncomputable def diagFun (x : E) : E :=
  ∑' n : ℕ, ((4 : ℝ)⁻¹ ^ n * x n) • e n

private noncomputable def diagMap : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := diagFun
      map_add' := fun x y => by
        simp only [diagFun, lp.coeFn_add, Pi.add_apply, mul_add, add_smul]
        exact (summable_diag_term x).tsum_add (summable_diag_term y)
      map_smul' := fun c x => by
        simp only [diagFun, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h : ∀ n : ℕ, ((4 : ℝ)⁻¹ ^ n * (c * x n)) • e n = c • (((4 : ℝ)⁻¹ ^ n * x n) • e n) := by
          intro n
          rw [smul_smul]
          congr 1
          ring
        simp_rw [h]
        exact ((summable_diag_term x).hasSum.const_smul c).tsum_eq }
    (∑' n : ℕ, (4 : ℝ)⁻¹ ^ n)
    (fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, diagFun]
      have hterm_le : ∀ n : ℕ, ‖((4 : ℝ)⁻¹ ^ n * x n) • e n‖ ≤ (4 : ℝ)⁻¹ ^ n * ‖x‖ := by
        intro n
        rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ n)]
        exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) x n) (by positivity)
      have hnorm : Summable (fun n : ℕ => ‖((4 : ℝ)⁻¹ ^ n * x n) • e n‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
          (summable_geom_inv4.mul_right ‖x‖)
      calc
        ‖∑' n : ℕ, ((4 : ℝ)⁻¹ ^ n * x n) • e n‖
            ≤ ∑' n : ℕ, ‖((4 : ℝ)⁻¹ ^ n * x n) • e n‖ := norm_tsum_le_tsum_norm hnorm
        _ ≤ ∑' n : ℕ, (4 : ℝ)⁻¹ ^ n * ‖x‖ :=
          hnorm.tsum_le_tsum hterm_le (summable_geom_inv4.mul_right ‖x‖)
        _ = (∑' n : ℕ, (4 : ℝ)⁻¹ ^ n) * ‖x‖ := tsum_mul_right)

private lemma diagMap_apply_coord (x : E) (k : ℕ) : (diagMap x) k = (4 : ℝ)⁻¹ ^ k * x k := by
  rw [← inner_e k (diagMap x)]
  change (innerSL ℝ (e k)) (∑' n : ℕ, ((4 : ℝ)⁻¹ ^ n * x n) • e n) = (4 : ℝ)⁻¹ ^ k * x k
  rw [(innerSL ℝ (e k)).map_tsum (summable_diag_term x)]
  have hterm : ∀ n : ℕ,
      (innerSL ℝ (e k)) (((4 : ℝ)⁻¹ ^ n * x n) • e n) =
        if n = k then (4 : ℝ)⁻¹ ^ k * x k else 0 := by
    intro n
    rw [map_smul, innerSL_apply_apply, inner_e_e]
    by_cases h : n = k
    · subst h; simp
    · have h' : k ≠ n := Ne.symm h
      simp [h, h']
  simp_rw [hterm]
  rw [tsum_ite_eq]

private lemma diagMap_e (n : ℕ) : diagMap (e n) = (4 : ℝ)⁻¹ ^ n • e n := by
  ext k
  rw [diagMap_apply_coord]
  by_cases h : k = n
  · subst h
    simp [e]
  · simp [e, h]

private lemma diagMap_injective : Function.Injective diagMap := by
  intro x y hxy
  ext k
  have hk : (diagMap x) k = (diagMap y) k := congrArg (fun z : E => z k) hxy
  rw [diagMap_apply_coord, diagMap_apply_coord] at hk
  exact mul_left_cancel₀ (by positivity : (4 : ℝ)⁻¹ ^ k ≠ 0) hk

private lemma diagMap_denseRange : DenseRange diagMap := by
  rw [Metric.denseRange_iff]
  intro y r hr
  have hsum : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, lp.single (E := fun _ : ℕ => ℝ) 2 n (y n))
      atTop (𝓝 y) :=
    (lp.hasSum_single (by norm_num) y).tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hsum
  obtain ⟨N, hN⟩ := hsum r hr
  refine ⟨∑ n ∈ Finset.range N, ((4 : ℝ) ^ n * y n) • e n, ?_⟩
  have hmap : diagMap (∑ n ∈ Finset.range N, ((4 : ℝ) ^ n * y n) • e n) =
      ∑ n ∈ Finset.range N, lp.single (E := fun _ : ℕ => ℝ) 2 n (y n) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, diagMap_e, smul_smul]
    have hinv : (4 : ℝ) ^ n * y n * (4 : ℝ)⁻¹ ^ n = y n := by
      rw [mul_comm ((4 : ℝ) ^ n), mul_assoc, ← mul_pow]
      norm_num
    rw [hinv]
    ext k
    by_cases hk : k = n
    · subst hk; simp [e]
    · simp [e, hk]
  rw [hmap, dist_comm]
  exact hN N le_rfl

private lemma dualEmbed_diagMap_eq (h : E) :
    dualEmbed diagMap h = (InnerProductSpace.toDual ℝ E) (diagMap h) := by
  ext v
  simp only [dualEmbed, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [diagMap_apply_coord, diagMap_apply_coord]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma dualEmbed_diagMap_injective : Function.Injective (dualEmbed diagMap) := by
  intro x y hxy
  rw [dualEmbed_diagMap_eq, dualEmbed_diagMap_eq] at hxy
  exact diagMap_injective ((InnerProductSpace.toDual ℝ E).injective hxy)

private lemma dualEmbed_diagMap_denseRange : DenseRange (dualEmbed diagMap) := by
  have heq : (dualEmbed diagMap : E → StrongDual ℝ E) =
      (InnerProductSpace.toDual ℝ E) ∘ diagMap := by
    ext h v
    exact congrArg (fun f : StrongDual ℝ E => f v) (dualEmbed_diagMap_eq h)
  rw [heq]
  exact (InnerProductSpace.toDual ℝ E).surjective.denseRange.comp
    diagMap_denseRange (InnerProductSpace.toDual ℝ E).continuous

private lemma tripleEmbed_diagMap_e (n : ℕ) :
    tripleEmbed diagMap (e n) = (16 : ℝ)⁻¹ ^ n • (InnerProductSpace.toDual ℝ E) (e n) := by
  simp only [tripleEmbed, ContinuousLinearMap.comp_apply]
  rw [dualEmbed_diagMap_eq, diagMap_e, map_smul, diagMap_e, smul_smul, map_smul]
  congr 1
  rw [← mul_pow]
  norm_num

private lemma norm_tripleEmbed_diagMap_e (n : ℕ) :
    ‖tripleEmbed diagMap (e n)‖ = (16 : ℝ)⁻¹ ^ n := by
  rw [tripleEmbed_diagMap_e, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (16 : ℝ)⁻¹ ^ n),
    LinearIsometryEquiv.norm_map, norm_e, mul_one]

private lemma exp_two_pow_le_geom {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.exp (-(2 : ℝ) ^ n * t) ≤ (Real.exp (-t)) ^ n := by
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  nlinarith

private lemma summable_u_term {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => Real.exp (-(2 : ℝ) ^ n * t) • e n) := by
  have hgeom : Summable (fun n : ℕ => (Real.exp (-t)) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_norm_bounded (g := fun n : ℕ => (Real.exp (-t)) ^ n) hgeom ?_
  intro n
  rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_two_pow_le_geom ht n

private noncomputable def u (t : ℝ) : E :=
  if 0 < t then ∑' n : ℕ, Real.exp (-(2 : ℝ) ^ n * t) • e n else 0

private lemma u_apply_coord {t : ℝ} (ht : 0 < t) (k : ℕ) :
    (u t) k = Real.exp (-(2 : ℝ) ^ k * t) := by
  rw [u, if_pos ht, ← inner_e k]
  change (innerSL ℝ (e k)) (∑' n : ℕ, Real.exp (-(2 : ℝ) ^ n * t) • e n) = _
  rw [(innerSL ℝ (e k)).map_tsum (summable_u_term ht)]
  have hterm : ∀ n : ℕ,
      (innerSL ℝ (e k)) (Real.exp (-(2 : ℝ) ^ n * t) • e n) =
        if n = k then Real.exp (-(2 : ℝ) ^ k * t) else 0 := by
    intro n
    rw [map_smul, innerSL_apply_apply, inner_e_e]
    by_cases h : n = k
    · subst h; simp
    · have h' : k ≠ n := Ne.symm h
      simp [h, h']
  simp_rw [hterm]
  rw [tsum_ite_eq]

private lemma norm_sq_u {t : ℝ} (ht : 0 < t) :
    ‖u t‖ ^ 2 = ∑' n : ℕ, Real.exp (-2 * (2 : ℝ) ^ n * t) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (u t)
  rw [h2] at h
  have hsq : ‖u t‖ ^ (2 : ℝ) = ‖u t‖ ^ (2 : ℕ) := Real.rpow_two ‖u t‖
  rw [← hsq, h]
  refine tsum_congr fun n => ?_
  rw [u_apply_coord ht n, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.rpow_two, sq, ← Real.exp_add]
  congr 1
  ring

private lemma continuousOn_u_Ioi : ContinuousOn u (Ioi (0 : ℝ)) := by
  intro t ht
  have hδ : 0 < t / 2 := half_pos ht
  have hcont_ici : ContinuousOn (fun s : ℝ => ∑' n : ℕ, Real.exp (-(2 : ℝ) ^ n * s) • e n)
      (Ici (t / 2)) := by
    refine continuousOn_tsum (u := fun n : ℕ => (Real.exp (-(t / 2))) ^ n) ?_ ?_ ?_
    · intro n
      fun_prop
    · exact summable_geometric_of_lt_one (by positivity)
        (Real.exp_lt_one_iff.mpr (by linarith))
    · intro n s hs
      rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc
        Real.exp (-(2 : ℝ) ^ n * s)
            ≤ Real.exp (-(2 : ℝ) ^ n * (t / 2)) := by
              refine Real.exp_le_exp.mpr ?_
              have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
              have hs' : t / 2 ≤ s := hs
              nlinarith
        _ ≤ (Real.exp (-(t / 2))) ^ n := exp_two_pow_le_geom hδ n
  have hcont_at : ContinuousAt (fun s : ℝ => ∑' n : ℕ, Real.exp (-(2 : ℝ) ^ n * s) • e n) t :=
    hcont_ici.continuousAt (Ici_mem_nhds (by linarith : t / 2 < t))
  have heq : (fun s : ℝ => ∑' n : ℕ, Real.exp (-(2 : ℝ) ^ n * s) • e n) =ᶠ[𝓝 t] u := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [u, if_pos (mem_Ioi.mp hs)]
  exact (hcont_at.congr heq).continuousWithinAt

private lemma memLp_u : MemLp u 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hmeas_Ioc : AEStronglyMeasurable u (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (continuousOn_u_Ioi.mono (fun _ hx => hx.1)).aestronglyMeasurable measurableSet_Ioc
  have hmeas : AEStronglyMeasurable u (volume.restrict (Icc (0 : ℝ) 1)) := by
    rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hmeas_Ioc
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine ⟨hmeas.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t => sq_nonneg ‖u t‖)]
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1,
      ENNReal.ofReal (‖u t‖ ^ 2) = ∑' n : ℕ, ENNReal.ofReal (Real.exp (-2 * (2 : ℝ) ^ n * t)) := by
    intro t ht
    rw [norm_sq_u ht.1]
    refine ENNReal.ofReal_tsum_of_nonneg (fun n => (Real.exp_pos _).le) ?_
    have hgeom : Summable (fun n : ℕ => (Real.exp (-t)) ^ n) :=
      summable_geometric_of_lt_one (by positivity) (Real.exp_lt_one_iff.mpr (by linarith [ht.1]))
    refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hgeom
    calc
      Real.exp (-2 * (2 : ℝ) ^ n * t)
          ≤ Real.exp (-(2 : ℝ) ^ n * t) := by
            refine Real.exp_le_exp.mpr ?_
            have : (0 : ℝ) ≤ (2 : ℝ) ^ n * t := by positivity [ht.1]
            linarith
      _ ≤ (Real.exp (-t)) ^ n := exp_two_pow_le_geom ht.1 n
  rw [setLIntegral_congr_fun measurableSet_Ioc hpt]
  rw [lintegral_tsum (fun n => by fun_prop)]
  have hbound : ∀ n : ℕ,
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-2 * (2 : ℝ) ^ n * t)) ≤
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) := by
    intro n
    have hcont_exp : Continuous (fun t : ℝ => Real.exp (-2 * (2 : ℝ) ^ n * t)) := by fun_prop
    have hint : IntegrableOn (fun t : ℝ => Real.exp (-2 * (2 : ℝ) ^ n * t)) (Ioc (0 : ℝ) 1) volume :=
      hcont_exp.integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun t => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    set c : ℝ := 2 * (2 : ℝ) ^ n
    have hc : 0 < c := by positivity
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => -(1 / c) * Real.exp (-c * t)) (Real.exp (-2 * (2 : ℝ) ^ n * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -c * t) (-c) x := by
        simpa using (hasDerivAt_id x).const_mul (-c)
      have h2 := h1.exp.const_mul (-(1 / c))
      have hval : -(1 / c) * (Real.exp (-c * x) * -c) = Real.exp (-2 * (2 : ℝ) ^ n * x) := by
        have hmul : -(1 / c) * (Real.exp (-c * x) * -c) = (c / c) * Real.exp (-c * x) := by ring
        rw [hmul, div_self hc.ne', one_mul]
        congr 1
        simp only [c]
        ring
      rwa [hval] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_exp.intervalIntegrable 0 1)]
    have hexp_pos : 0 < Real.exp (-c * 1) := Real.exp_pos _
    have hval : -(1 / c) * Real.exp (-c * 1) - -(1 / c) * Real.exp (-c * 0) =
        (1 / c) * (1 - Real.exp (-c * 1)) := by
      simp [mul_sub]
      ring
    rw [hval]
    have hle : (1 / c) * (1 - Real.exp (-c * 1)) ≤ 1 / c := by
      have : 1 - Real.exp (-c * 1) ≤ 1 := by linarith
      exact mul_le_of_le_one_right (by positivity) this
    calc
      (1 / c) * (1 - Real.exp (-c * 1)) ≤ 1 / c := hle
      _ = (2 : ℝ)⁻¹ ^ (n + 1) := by
        simp only [c, pow_succ, inv_pow, one_div]
        field_simp
  calc
    ∑' n : ℕ, ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-2 * (2 : ℝ) ^ n * t))
        ≤ ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) := ENNReal.tsum_le_tsum hbound
    _ < ∞ := by
      refine Summable.tsum_ofReal_lt_top ?_
      have h2 : Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) :=
        summable_geometric_of_lt_one (by positivity) (by norm_num)
      simpa [pow_succ] using h2.mul_right (2 : ℝ)⁻¹

private noncomputable def u' (t : ℝ) : StrongDual ℝ E :=
  ∑' n : ℕ, (-(2 : ℝ) ^ n * Real.exp (-(2 : ℝ) ^ n * t)) • tripleEmbed diagMap (e n)

private lemma norm_u'_term_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(-(2 : ℝ) ^ n * Real.exp (-(2 : ℝ) ^ n * t)) • tripleEmbed diagMap (e n)‖ ≤
      (8 : ℝ)⁻¹ ^ n := by
  rw [norm_smul, norm_tripleEmbed_diagMap_e, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n),
    abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-(2 : ℝ) ^ n * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity])
  calc
    (2 : ℝ) ^ n * Real.exp (-(2 : ℝ) ^ n * t) * (16 : ℝ)⁻¹ ^ n
        ≤ (2 : ℝ) ^ n * 1 * (16 : ℝ)⁻¹ ^ n := by
          gcongr
    _ = (8 : ℝ)⁻¹ ^ n := by
      rw [mul_one, ← mul_pow]
      norm_num

private lemma continuousOn_u'_Ici : ContinuousOn u' (Ici (0 : ℝ)) := by
  refine continuousOn_tsum (u := fun n : ℕ => (8 : ℝ)⁻¹ ^ n) ?_ summable_geom_inv8 ?_
  · intro n
    fun_prop
  · intro n t ht
    exact norm_u'_term_le n ht

private lemma memLp_u' : MemLp u' 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hcont : ContinuousOn u' (Icc (0 : ℝ) 1) :=
    continuousOn_u'_Ici.mono (fun _ hx => hx.1)
  have hmeas : AEStronglyMeasurable u' (volume.restrict (Icc (0 : ℝ) 1)) :=
    hcont.aestronglyMeasurable measurableSet_Icc
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  exact (hcont.norm.pow 2).integrableOn_Icc

private lemma tripleEmbed_u_eq_tsum {t : ℝ} (ht : 0 < t) :
    tripleEmbed diagMap (u t) =
      ∑' n : ℕ, Real.exp (-(2 : ℝ) ^ n * t) • tripleEmbed diagMap (e n) := by
  rw [u, if_pos ht, (tripleEmbed diagMap).map_tsum (summable_u_term ht)]
  refine tsum_congr fun n => ?_
  rw [map_smul]

private lemma hasDerivAt_tripleEmbed_u {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => tripleEmbed diagMap (u s)) (u' t) t := by
  have htsum : HasDerivAt
      (fun s : ℝ => ∑' n : ℕ, Real.exp (-(2 : ℝ) ^ n * s) • tripleEmbed diagMap (e n))
      (u' t) t := by
    rw [u']
    refine hasDerivAt_tsum_of_isPreconnected
      (F := StrongDual ℝ E)
      (g := fun n s => Real.exp (-(2 : ℝ) ^ n * s) • tripleEmbed diagMap (e n))
      (g' := fun n s => (-(2 : ℝ) ^ n * Real.exp (-(2 : ℝ) ^ n * s)) • tripleEmbed diagMap (e n))
      (u := fun n : ℕ => (8 : ℝ)⁻¹ ^ n)
      (t := Ioi (0 : ℝ))
      (y₀ := 1)
      summable_geom_inv8 isOpen_Ioi isPreconnected_Ioi
      ?_ ?_ (by norm_num : (1 : ℝ) ∈ Ioi (0 : ℝ)) ?_ ht
    · intro n s _
      have h1 : HasDerivAt (fun x : ℝ => -(2 : ℝ) ^ n * x) (-(2 : ℝ) ^ n) s := by
        simpa using (hasDerivAt_id s).const_mul (-(2 : ℝ) ^ n)
      have h2 := h1.exp.smul_const (tripleEmbed diagMap (e n))
      convert h2 using 1
      congr 1
      ring
    · intro n s hs
      exact norm_u'_term_le n (le_of_lt hs)
    · refine Summable.of_norm_bounded (g := fun n : ℕ => (16 : ℝ)⁻¹ ^ n) summable_geom_inv16 ?_
      intro n
      rw [norm_smul, norm_tripleEmbed_diagMap_e, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-(2 : ℝ) ^ n * 1) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity])
      nlinarith [show (0 : ℝ) ≤ (16 : ℝ)⁻¹ ^ n by positivity]
  refine htsum.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact tripleEmbed_u_eq_tsum hs

private lemma weak_deriv_u (φ : ℝ → ℝ) (hφ : ContDiff ℝ ⊤ φ) (hsupp : tsupport φ ⊆ Ioo (0 : ℝ) 1) :
    ∫ t in Ioo (0 : ℝ) 1, deriv φ t • tripleEmbed diagMap (u t) =
      -(∫ t in Ioo (0 : ℝ) 1, φ t • u' t) := by
  let F : ℝ → StrongDual ℝ E := fun t => φ t • tripleEmbed diagMap (u t)
  let F1 : ℝ → StrongDual ℝ E := fun t => deriv φ t • tripleEmbed diagMap (u t)
  let F2 : ℝ → StrongDual ℝ E := fun t => φ t • u' t
  have hφ_zero_of : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport hx
  have hφ0 : φ 0 = 0 := hφ_zero_of 0 (fun h => by linarith [(hsupp h).1])
  have hφ1 : φ 1 = 0 := hφ_zero_of 1 (fun h => by linarith [(hsupp h).2])
  have hF_zero_nhds : ∀ x ∉ tsupport φ, F =ᶠ[𝓝 x] 0 := by
    intro x hx
    have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
    filter_upwards [hopen.mem_nhds hx] with y hy
    simp [F, hφ_zero_of y hy]
  have hF1_zero_nhds : ∀ x ∉ tsupport φ, F1 =ᶠ[𝓝 x] 0 := by
    intro x hx
    have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
    filter_upwards [hopen.mem_nhds hx] with y hy
    have hφy : φ =ᶠ[𝓝 y] 0 := by
      filter_upwards [hopen.mem_nhds hy] with z hz
      exact hφ_zero_of z hz
    have hd : deriv φ y = 0 := by
      rw [hφy.deriv_eq]
      simp
    simp [F1, hd]
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) 1) := by
    intro x _
    by_cases hx : x ∈ tsupport φ
    · have hx_pos : 0 < x := (hsupp hx).1
      have hφc : ContinuousAt φ x := hφ.continuous.continuousAt
      have huc : ContinuousAt (fun s => tripleEmbed diagMap (u s)) x :=
        (hasDerivAt_tripleEmbed_u hx_pos).continuousAt
      exact (hφc.smul huc).continuousWithinAt
    · exact (continuousAt_const.congr (hF_zero_nhds x hx).symm).continuousWithinAt
  have hF_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F1 x + F2 x) x := by
    intro x hx
    have hφd : HasDerivAt φ (deriv φ x) x :=
      (hφ.differentiable (by simp)).differentiableAt.hasDerivAt
    have hud : HasDerivAt (fun s => tripleEmbed diagMap (u s)) (u' x) x :=
      hasDerivAt_tripleEmbed_u hx.1
    rw [add_comm]
    exact hφd.smul hud
  have hF1_cont : ContinuousOn F1 (Icc (0 : ℝ) 1) := by
    intro x _
    by_cases hx : x ∈ tsupport φ
    · have hx_pos : 0 < x := (hsupp hx).1
      have hφd : ContinuousAt (deriv φ) x := (hφ.continuous_deriv (by simp)).continuousAt
      have huc : ContinuousAt (fun s => tripleEmbed diagMap (u s)) x :=
        (hasDerivAt_tripleEmbed_u hx_pos).continuousAt
      exact (hφd.smul huc).continuousWithinAt
    · exact (continuousAt_const.congr (hF1_zero_nhds x hx).symm).continuousWithinAt
  have hF2_cont : ContinuousOn F2 (Icc (0 : ℝ) 1) :=
    hφ.continuous.continuousOn.smul (continuousOn_u'_Ici.mono (fun _ hx => hx.1))
  have hF1_int : IntervalIntegrable F1 volume 0 1 := hF1_cont.intervalIntegrable_of_Icc (by norm_num)
  have hF2_int : IntervalIntegrable F2 volume 0 1 := hF2_cont.intervalIntegrable_of_Icc (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    hF_cont hF_deriv (hF1_int.add hF2_int)
  have hF0 : F 0 = 0 := by simp [F, hφ0]
  have hF1_end : F 1 = 0 := by simp [F, hφ1]
  rw [hF1_end, hF0, sub_self, intervalIntegral.integral_add hF1_int hF2_int] at hftc
  have h1 : ∫ t in (0 : ℝ)..1, F1 t = ∫ t in Ioo (0 : ℝ) 1, F1 t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
  have h2 : ∫ t in (0 : ℝ)..1, F2 t = ∫ t in Ioo (0 : ℝ) 1, F2 t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
  rw [h1, h2] at hftc
  exact eq_neg_of_add_eq_zero_left hftc

private lemma not_exists_continuous_rep :
    ¬ ∃ uCont : ℝ → E, ContinuousOn uCont (Icc (0 : ℝ) 1) ∧
        u =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] uCont := by
  rintro ⟨uCont, hcont, hae⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  set B : ℝ := max M 0
  obtain ⟨N, hN⟩ := exists_nat_gt (B ^ 2 * Real.exp 1)
  have hNpos : 1 ≤ N := by
    by_contra h
    push Not at h
    have hN0 : N = 0 := Nat.lt_one_iff.mp h
    rw [hN0] at hN
    simp only [Nat.cast_zero] at hN
    have : 0 ≤ B ^ 2 * Real.exp 1 := by positivity
    linarith
  set s : Set ℝ := Ioc (0 : ℝ) ((2 : ℝ)⁻¹ ^ N)
  have hs_sub : s ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    refine ⟨ht.1.le, ht.2.trans ?_⟩
    exact pow_le_one₀ (by positivity) (by norm_num)
  have hne : ∀ t ∈ s, u t ≠ uCont t := by
    intro t ht heq
    have hnorm_le : ‖uCont t‖ ≤ B := (hM t (hs_sub ht)).trans (le_max_left M 0)
    have hnorm_sq_le : ‖uCont t‖ ^ 2 ≤ B ^ 2 := by
      nlinarith [norm_nonneg (uCont t), hM0]
    have hsum_summable : Summable (fun n : ℕ => Real.exp (-2 * (2 : ℝ) ^ n * t)) := by
      have hgeom : Summable (fun n : ℕ => (Real.exp (-t)) ^ n) :=
        summable_geometric_of_lt_one (by positivity) (Real.exp_lt_one_iff.mpr (by linarith [ht.1]))
      refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hgeom
      calc
        Real.exp (-2 * (2 : ℝ) ^ n * t)
            ≤ Real.exp (-(2 : ℝ) ^ n * t) := by
              refine Real.exp_le_exp.mpr ?_
              have : (0 : ℝ) ≤ (2 : ℝ) ^ n * t := by positivity [ht.1]
              linarith
        _ ≤ (Real.exp (-t)) ^ n := exp_two_pow_le_geom ht.1 n
    have hlower : (N : ℝ) * Real.exp (-1) ≤ ‖u t‖ ^ 2 := by
      rw [norm_sq_u ht.1]
      calc
        (N : ℝ) * Real.exp (-1)
            = ∑ _n ∈ Finset.range N, Real.exp (-1) := by simp
        _ ≤ ∑ n ∈ Finset.range N, Real.exp (-2 * (2 : ℝ) ^ n * t) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_range] at hn
          refine Real.exp_le_exp.mpr ?_
          have hpow : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ N :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hn)
          have hmul : 2 * (2 : ℝ) ^ n * t ≤ 1 := by
            calc
              2 * (2 : ℝ) ^ n * t = (2 : ℝ) ^ (n + 1) * t := by rw [pow_succ]; ring
              _ ≤ (2 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ N :=
                mul_le_mul hpow ht.2 ht.1.le (by positivity)
              _ = 1 := by rw [← mul_pow]; norm_num
          linarith
        _ ≤ ∑' n : ℕ, Real.exp (-2 * (2 : ℝ) ^ n * t) :=
          hsum_summable.sum_le_tsum (Finset.range N) (fun n _ => (Real.exp_pos _).le)
    have hstrict : B ^ 2 < (N : ℝ) * Real.exp (-1) := by
      have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1
      have hmul : B ^ 2 * Real.exp 1 * Real.exp (-1) < (N : ℝ) * Real.exp (-1) :=
        mul_lt_mul_of_pos_right hN (Real.exp_pos _)
      have hcancel : Real.exp 1 * Real.exp (-1) = 1 := by
        rw [← Real.exp_add]; simp
      rw [mul_assoc, hcancel, mul_one] at hmul
      exact hmul
    rw [heq] at hlower
    linarith
  have hzero : volume s = 0 := by
    have hsub : s ⊆ {t | u t ≠ uCont t} := hne
    have hzero_res : volume.restrict (Icc (0 : ℝ) 1) s = 0 :=
      measure_mono_null hsub hae
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hs_sub] at hzero_res
    exact hzero_res
  have hpos : (0 : ℝ≥0∞) < volume s := by
    rw [Real.volume_Ioc]
    simp only [sub_zero]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  rw [hzero] at hpos
  exact lt_irrefl 0 hpos

end OMA_mo_181400_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181400.main) := by
  intro hmain
  have hrep := hmain OMA_mo_181400_Proof.E OMA_mo_181400_Proof.E
    OMA_mo_181400_Proof.diagMap
    OMA_mo_181400_Proof.diagMap_injective
    OMA_mo_181400_Proof.diagMap_denseRange
    OMA_mo_181400_Proof.dualEmbed_diagMap_injective
    OMA_mo_181400_Proof.dualEmbed_diagMap_denseRange
    OMA_mo_181400_Proof.u
    ⟨OMA_mo_181400_Proof.memLp_u, OMA_mo_181400_Proof.u',
      OMA_mo_181400_Proof.memLp_u', OMA_mo_181400_Proof.weak_deriv_u⟩
  exact OMA_mo_181400_Proof.not_exists_continuous_rep hrep
