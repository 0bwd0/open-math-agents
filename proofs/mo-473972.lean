import OMAStatements.S_mo_473972
import Mathlib

open MeasureTheory OMA.S_mo_473972

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def e0 : E2 := EuclideanSpace.single 0 1
private noncomputable def e1 : E2 := EuclideanSpace.single 1 1
private noncomputable def p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
private noncomputable def p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)

private noncomputable def Aop : E2 →ₗ[ℝ] E2 where
  toFun v := ((1 / 2 : ℝ) * v 0) • e0 + (v 1) • e1
  map_add' v w := by
    ext i
    fin_cases i <;> (simp [e0, e1]; try ring)
  map_smul' c v := by
    ext i
    fin_cases i <;> (simp [e0, e1]; try ring)

private lemma Aop_apply_0 (v : E2) : Aop v 0 = (1 / 2 : ℝ) * v 0 := by
  simp [Aop, e0, e1]

private lemma Aop_apply_1 (v : E2) : Aop v 1 = v 1 := by
  simp [Aop, e0, e1]

private lemma inner_E2 (v w : E2) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_E2 (v : E2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_E2]
  ring

private noncomputable def ufun (x : E2) : ℝ :=
  -13 * x 1 + 6 * (x 0) ^ 2 * x 1 - (x 1) ^ 3

private noncomputable def gfun (x : E2) : E2 :=
  (12 * x 0 * x 1) • e0 + (-13 + 6 * (x 0) ^ 2 - 3 * (x 1) ^ 2) • e1

private lemma gfun_apply_0 (x : E2) : gfun x 0 = 12 * x 0 * x 1 := by
  simp [gfun, e0, e1]

private lemma gfun_apply_1 (x : E2) : gfun x 1 = -13 + 6 * (x 0) ^ 2 - 3 * (x 1) ^ 2 := by
  simp [gfun, e0, e1]

private lemma hasGradientAt_ufun (x : E2) : HasGradientAt ufun (gfun x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt (fun y : E2 => y 0) p0 x := by
    simpa only [p0, EuclideanSpace.coe_proj] using p0.hasFDerivAt (x := x)
  have h1 : HasFDerivAt (fun y : E2 => y 1) p1 x := by
    simpa only [p1, EuclideanSpace.coe_proj] using p1.hasFDerivAt (x := x)
  have hu : HasFDerivAt ufun
      ((-13 : ℝ) • p1 +
        ((6 * (x 0) ^ 2) • p1 +
          x 1 • ((6 : ℝ) • ((2 * (x 0) ^ 1) • p0))) -
        (3 * (x 1) ^ 2) • p1) x := by
    have ht1 : HasFDerivAt (fun y : E2 => (-13 : ℝ) * y 1) ((-13 : ℝ) • p1) x :=
      h1.const_mul (-13)
    have h0sq : HasFDerivAt (fun y : E2 => (y 0) ^ 2) ((2 * (x 0) ^ 1) • p0) x := by
      simpa using h0.pow 2
    have h60sq : HasFDerivAt (fun y : E2 => 6 * (y 0) ^ 2)
        ((6 : ℝ) • ((2 * (x 0) ^ 1) • p0)) x :=
      h0sq.const_mul 6
    have ht2 : HasFDerivAt (fun y : E2 => 6 * (y 0) ^ 2 * y 1)
        ((6 * (x 0) ^ 2) • p1 + x 1 • ((6 : ℝ) • ((2 * (x 0) ^ 1) • p0))) x :=
      h60sq.mul h1
    have ht3 : HasFDerivAt (fun y : E2 => (y 1) ^ 3) ((3 * (x 1) ^ 2) • p1) x := by
      simpa using h1.pow 3
    exact (ht1.add ht2).sub ht3
  have heq : (-13 : ℝ) • p1 +
      ((6 * (x 0) ^ 2) • p1 +
        x 1 • ((6 : ℝ) • ((2 * (x 0) ^ 1) • p0))) -
      (3 * (x 1) ^ 2) • p1 = InnerProductSpace.toDual ℝ E2 (gfun x) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [InnerProductSpace.toDual_apply_apply, inner_E2, gfun_apply_0, gfun_apply_1, p0, p1]
    ring
  rwa [heq] at hu

private lemma gradient_ufun : gradient ufun = gfun :=
  gradient_eq hasGradientAt_ufun

private lemma div_A_grad_ufun (x : E2) :
    divergence (fun y => Aop (gradient ufun y)) x = 0 := by
  have hF : (fun y => Aop (gradient ufun y)) =
      fun y => (6 * y 0 * y 1) • e0 + (-13 + 6 * (y 0) ^ 2 - 3 * (y 1) ^ 2) • e1 := by
    ext y i
    rw [gradient_ufun]
    fin_cases i
    · simp [Aop_apply_0, gfun_apply_0, e0, e1]; ring
    · simp [Aop_apply_1, gfun_apply_1, e0, e1]
  rw [divergence, hF]
  have h0 : HasFDerivAt (fun y : E2 => y 0) p0 x := by
    simpa only [p0, EuclideanSpace.coe_proj] using p0.hasFDerivAt (x := x)
  have h1 : HasFDerivAt (fun y : E2 => y 1) p1 x := by
    simpa only [p1, EuclideanSpace.coe_proj] using p1.hasFDerivAt (x := x)
  have hc0 : HasFDerivAt (fun y : E2 => 6 * y 0 * y 1)
      ((6 * x 0) • p1 + x 1 • ((6 : ℝ) • p0)) x :=
    (h0.const_mul 6).mul h1
  have hc1 : HasFDerivAt (fun y : E2 => -13 + 6 * (y 0) ^ 2 - 3 * (y 1) ^ 2)
      ((0 : E2 →L[ℝ] ℝ) + (6 : ℝ) • ((2 * (x 0) ^ 1) • p0) -
        (3 : ℝ) • ((2 * (x 1) ^ 1) • p1)) x := by
    have h0sq : HasFDerivAt (fun y : E2 => (y 0) ^ 2) ((2 * (x 0) ^ 1) • p0) x := by
      simpa using h0.pow 2
    have h1sq : HasFDerivAt (fun y : E2 => (y 1) ^ 2) ((2 * (x 1) ^ 1) • p1) x := by
      simpa using h1.pow 2
    exact ((hasFDerivAt_const (-13 : ℝ) x).add (h0sq.const_mul 6)).sub (h1sq.const_mul 3)
  have hFd : HasFDerivAt
      (fun y : E2 => (6 * y 0 * y 1) • e0 + (-13 + 6 * (y 0) ^ 2 - 3 * (y 1) ^ 2) • e1)
      (((6 * x 0) • p1 + x 1 • ((6 : ℝ) • p0)).smulRight e0 +
        ((0 : E2 →L[ℝ] ℝ) + (6 : ℝ) • ((2 * (x 0) ^ 1) • p0) -
          (3 : ℝ) • ((2 * (x 1) ^ 1) • p1)).smulRight e1) x :=
    (hc0.smul_const e0).add (hc1.smul_const e1)
  rw [hFd.fderiv, Fin.sum_univ_two]
  simp [e0, e1, p0, p1]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473972.main) := by
  intro hmain
  have hsymm : ∀ v w : E2, inner ℝ (Aop v) w = inner ℝ v (Aop w) := by
    intro v w
    rw [inner_E2, inner_E2, Aop_apply_0, Aop_apply_1, Aop_apply_0, Aop_apply_1]
    ring
  have hellip : ∀ v : E2,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ inner ℝ (Aop v) v ∧ inner ℝ (Aop v) v ≤ (1 : ℝ) * ‖v‖ ^ 2 := by
    intro v
    rw [norm_sq_E2, inner_E2, Aop_apply_0, Aop_apply_1]
    constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) ufun := by
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E2 => x 0) := by
      simpa only [EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff (n := (⊤ : ℕ∞))
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E2 => x 1) := by
      simpa only [EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff (n := (⊤ : ℕ∞))
    exact ((contDiff_const.mul h1).add ((contDiff_const.mul (h0.pow 2)).mul h1)).sub (h1.pow 3)
  have hint := hmain 2 (by norm_num) (1 / 2) 1 (by norm_num) (by norm_num)
    Aop hsymm hellip ufun hsmooth div_A_grad_ufun
  let S := Metric.sphere (0 : E2) 1
  let f : S → ℝ := fun x =>
    -(inner ℝ (Aop (gradient ufun (x : E2))) (x : E2) *
      inner ℝ ((1 : ℝ) • gradient ufun (x : E2) - Aop (gradient ufun (x : E2))) (x : E2))
  have hf_eq : ∀ x : S,
      f x = 6 * ((x : E2) 0) ^ 2 * ((x : E2) 1) ^ 2 *
        (13 + 3 * ((x : E2) 1) ^ 2 - 12 * ((x : E2) 0) ^ 2) := by
    intro x
    simp only [f, gradient_ufun, inner_E2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Aop_apply_0, Aop_apply_1, gfun_apply_0, gfun_apply_1]
    ring
  have hf_nonneg : 0 ≤ f := by
    intro x
    rw [hf_eq x]
    have hx : ‖(x : E2)‖ = 1 := by
      rw [← dist_zero_right]
      exact Metric.mem_sphere.mp x.property
    have hsq : ((x : E2) 0) ^ 2 + ((x : E2) 1) ^ 2 = 1 := by
      rw [← norm_sq_E2, hx, one_pow]
    have h1 : 0 ≤ ((x : E2) 0) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ((x : E2) 1) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ 13 + 3 * ((x : E2) 1) ^ 2 - 12 * ((x : E2) 0) ^ 2 := by linarith
    positivity
  have hf_cont : Continuous f := by
    have hfn : f = fun x : S =>
        6 * ((x : E2) 0) ^ 2 * ((x : E2) 1) ^ 2 *
          (13 + 3 * ((x : E2) 1) ^ 2 - 12 * ((x : E2) 0) ^ 2) := funext hf_eq
    rw [hfn]
    have hc0 : Continuous (fun x : S => (x : E2) 0) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
    have hc1 : Continuous (fun x : S => (x : E2) 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
    fun_prop
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E2) 1)
  have hf_int : Integrable f (volume.toSphere) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  let x0_vec : E2 := (1 / Real.sqrt 2) • e0 + (1 / Real.sqrt 2) • e1
  have hx0_0 : x0_vec 0 = 1 / Real.sqrt 2 := by
    simp [x0_vec, e0, e1]
  have hx0_1 : x0_vec 1 = 1 / Real.sqrt 2 := by
    simp [x0_vec, e0, e1]
  have hx0_mem : x0_vec ∈ S := by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖x0_vec‖ ^ 2 = 1 := by
      rw [norm_sq_E2, hx0_0, hx0_1]
      norm_num [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [norm_nonneg x0_vec]
  let x0 : S := ⟨x0_vec, hx0_mem⟩
  have hfx0_pos : 0 < f x0 := by
    rw [hf_eq x0]
    change 0 < 6 * (x0_vec 0) ^ 2 * (x0_vec 1) ^ 2 *
      (13 + 3 * (x0_vec 1) ^ 2 - 12 * (x0_vec 0) ^ 2)
    rw [hx0_0, hx0_1]
    norm_num [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hopen : IsOpen (Function.support f) :=
    isOpen_ne_fun hf_cont continuous_const
  have hnhds : Function.support f ∈ nhds x0 :=
    hopen.mem_nhds (ne_of_gt hfx0_pos)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hsupp_pos : 0 < volume.toSphere (Function.support f) := by
    have h1 := Measure.toSphereBallBound_mul_measure_unitBall_le_toSphere_ball
      (μ := (volume : Measure E2)) hε x0
    have hbound_pos : (0 : ENNReal) < Measure.toSphereBallBound (Module.finrank ℝ E2) ε :=
      ENNReal.coe_pos.mpr (Measure.toSphereBallBound_pos _ ε)
    have hvol_pos : (0 : ENNReal) < volume (Metric.ball (0 : E2) 1) :=
      Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
    have hmul_pos :
        (0 : ENNReal) < Measure.toSphereBallBound (Module.finrank ℝ E2) ε *
          volume (Metric.ball (0 : E2) 1) :=
      ENNReal.mul_pos hbound_pos.ne' hvol_pos.ne'
    exact lt_of_lt_of_le (lt_of_lt_of_le hmul_pos h1) (measure_mono hball)
  have hf_pos : 0 < ∫ x : S, f x ∂(volume.toSphere) :=
    (integral_pos_iff_support_of_nonneg hf_nonneg hf_int).mpr hsupp_pos
  have hneg : (∫ x : S, f x ∂(volume.toSphere)) =
      -(∫ x : S,
        inner ℝ (Aop (gradient ufun (x : E2))) (x : E2) *
        inner ℝ ((1 : ℝ) • gradient ufun (x : E2) - Aop (gradient ufun (x : E2))) (x : E2)
        ∂(volume.toSphere)) :=
    integral_neg _
  linarith
