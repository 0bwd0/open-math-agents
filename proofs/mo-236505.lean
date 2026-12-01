import OMAStatements.S_mo_236505
import Mathlib

open OMA.S_mo_236505 MeasureTheory

private noncomputable def ind (a : ℝ) (x : ℝ) : ℝ :=
  (Set.Icc a (a + 1)).indicator (fun _ => (1 : ℝ)) x

private lemma ind_nonneg (a x : ℝ) : 0 ≤ ind a x := by
  unfold ind
  by_cases h : x ∈ Set.Icc a (a + 1) <;> simp [h]

private lemma mul_ind_eq_indicator (a : ℝ) (f : ℝ → ℝ) :
    (fun x => f x * ind a x) = (Set.Icc a (a + 1)).indicator f := by
  ext x
  unfold ind
  by_cases h : x ∈ Set.Icc a (a + 1) <;> simp [h]

private lemma integrable_mul_ind (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun x => f x * ind a x) := by
  rw [mul_ind_eq_indicator]
  exact (integrable_indicator_iff measurableSet_Icc).mpr hf.integrableOn_Icc

private lemma integrable_ind (a : ℝ) : Integrable (ind a) := by
  have h := integrable_mul_ind a (f := fun _ => (1 : ℝ)) continuous_const
  simpa only [one_mul] using h

private lemma integral_mul_ind (a : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x * ind a x = ∫ x in a..(a + 1), f x := by
  rw [mul_ind_eq_indicator, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]

private lemma integral_ind (a : ℝ) : ∫ x, ind a x = 1 := by
  have h := integral_mul_ind a (fun _ => (1 : ℝ))
  simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
  linarith

private lemma integral_id_mul_ind (a : ℝ) : ∫ x, x * ind a x = a + 1 / 2 := by
  rw [integral_mul_ind a (fun x => x)]
  have h : (fun x : ℝ => x) = (fun x : ℝ => x ^ 1) := by ext x; simp
  rw [h, integral_pow]
  norm_num
  ring

private lemma integral_sq_mul_ind (a : ℝ) : ∫ x, x ^ 2 * ind a x = a ^ 2 + a + 1 / 3 := by
  rw [integral_mul_ind a (fun x => x ^ 2), integral_pow]
  norm_num
  ring

private lemma integral_sub_mul_ind (a μ : ℝ) :
    ∫ x, (x - μ) * ind a x = a + 1 / 2 - μ := by
  have h1 : (fun x => (x - μ) * ind a x) = (fun x => x * ind a x - μ * ind a x) := by
    ext x; ring
  have hi1 : Integrable (fun x => x * ind a x) := integrable_mul_ind a continuous_id
  have hi0 : Integrable (fun x => μ * ind a x) := integrable_mul_ind a continuous_const
  rw [h1, integral_sub hi1 hi0, integral_id_mul_ind, integral_const_mul, integral_ind]
  ring

private lemma integral_sub_sq_mul_ind (a μ : ℝ) :
    ∫ x, (x - μ) ^ 2 * ind a x = a ^ 2 + a + 1 / 3 - 2 * μ * (a + 1 / 2) + μ ^ 2 := by
  have h1 : (fun x => (x - μ) ^ 2 * ind a x) =
      (fun x => (x ^ 2 * ind a x - (2 * μ) * (x * ind a x)) + μ ^ 2 * ind a x) := by
    ext x; ring
  have hi2 : Integrable (fun x => x ^ 2 * ind a x) := integrable_mul_ind a (continuous_pow 2)
  have hi1 : Integrable (fun x => (2 * μ) * (x * ind a x)) :=
    (integrable_mul_ind a continuous_id).const_mul (2 * μ)
  have hi21 : Integrable (fun x => x ^ 2 * ind a x - (2 * μ) * (x * ind a x)) := hi2.sub hi1
  have hi0 : Integrable (fun x => μ ^ 2 * ind a x) := integrable_mul_ind a continuous_const
  rw [h1, integral_add hi21 hi0, integral_sub hi2 hi1,
    integral_const_mul, integral_const_mul,
    integral_sq_mul_ind, integral_id_mul_ind, integral_ind]
  ring

private noncomputable def mixDensity (δ M : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 - δ) * (ind 0 z.1 * ind 0 z.2) + δ * (ind M z.1 * ind M z.2)

private lemma integrable_mul_mixDensity (δ M : ℝ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun z : ℝ × ℝ => f z.1 * g z.2 * mixDensity δ M z) := by
  have hEq : (fun z : ℝ × ℝ => f z.1 * g z.2 * mixDensity δ M z) =
      (fun z : ℝ × ℝ =>
        (1 - δ) * ((f z.1 * ind 0 z.1) * (g z.2 * ind 0 z.2)) +
        δ * ((f z.1 * ind M z.1) * (g z.2 * ind M z.2))) := by
    ext z; unfold mixDensity; ring
  rw [hEq, Measure.volume_eq_prod]
  have h0 : Integrable (fun z : ℝ × ℝ => (f z.1 * ind 0 z.1) * (g z.2 * ind 0 z.2))
      (volume.prod volume) :=
    (integrable_mul_ind 0 hf).mul_prod (integrable_mul_ind 0 hg)
  have hM : Integrable (fun z : ℝ × ℝ => (f z.1 * ind M z.1) * (g z.2 * ind M z.2))
      (volume.prod volume) :=
    (integrable_mul_ind M hf).mul_prod (integrable_mul_ind M hg)
  exact (h0.const_mul (1 - δ)).add (hM.const_mul δ)

private lemma integral_mul_mixDensity (δ M : ℝ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ z : ℝ × ℝ, f z.1 * g z.2 * mixDensity δ M z =
      (1 - δ) * ((∫ x, f x * ind 0 x) * (∫ y, g y * ind 0 y)) +
      δ * ((∫ x, f x * ind M x) * (∫ y, g y * ind M y)) := by
  have hEq : (fun z : ℝ × ℝ => f z.1 * g z.2 * mixDensity δ M z) =
      (fun z : ℝ × ℝ =>
        (1 - δ) * ((f z.1 * ind 0 z.1) * (g z.2 * ind 0 z.2)) +
        δ * ((f z.1 * ind M z.1) * (g z.2 * ind M z.2))) := by
    ext z; unfold mixDensity; ring
  rw [hEq, Measure.volume_eq_prod]
  have h0 : Integrable (fun z : ℝ × ℝ => (f z.1 * ind 0 z.1) * (g z.2 * ind 0 z.2))
      (volume.prod volume) :=
    (integrable_mul_ind 0 hf).mul_prod (integrable_mul_ind 0 hg)
  have hM : Integrable (fun z : ℝ × ℝ => (f z.1 * ind M z.1) * (g z.2 * ind M z.2))
      (volume.prod volume) :=
    (integrable_mul_ind M hf).mul_prod (integrable_mul_ind M hg)
  rw [integral_add (h0.const_mul (1 - δ)) (hM.const_mul δ),
    integral_const_mul, integral_const_mul,
    integral_prod_mul (fun x => f x * ind 0 x) (fun y => g y * ind 0 y),
    integral_prod_mul (fun x => f x * ind M x) (fun y => g y * ind M y)]

private lemma marginalX_mixDensity (δ M x : ℝ) :
    marginalX (mixDensity δ M) x = (1 - δ) * ind 0 x + δ * ind M x := by
  unfold marginalX mixDensity
  have h1 : Integrable (fun y => (1 - δ) * (ind 0 x * ind 0 y)) := by
    have : (fun y => (1 - δ) * (ind 0 x * ind 0 y)) = (fun y => ((1 - δ) * ind 0 x) * ind 0 y) := by
      ext y; ring
    rw [this]
    exact (integrable_ind 0).const_mul _
  have h2 : Integrable (fun y => δ * (ind M x * ind M y)) := by
    have : (fun y => δ * (ind M x * ind M y)) = (fun y => (δ * ind M x) * ind M y) := by
      ext y; ring
    rw [this]
    exact (integrable_ind M).const_mul _
  rw [integral_add h1 h2]
  have hi1 : ∫ y, (1 - δ) * (ind 0 x * ind 0 y) = (1 - δ) * ind 0 x := by
    have : (fun y => (1 - δ) * (ind 0 x * ind 0 y)) = (fun y => ((1 - δ) * ind 0 x) * ind 0 y) := by
      ext y; ring
    rw [this, integral_const_mul, integral_ind, mul_one]
  have hi2 : ∫ y, δ * (ind M x * ind M y) = δ * ind M x := by
    have : (fun y => δ * (ind M x * ind M y)) = (fun y => (δ * ind M x) * ind M y) := by
      ext y; ring
    rw [this, integral_const_mul, integral_ind, mul_one]
  rw [hi1, hi2]

private lemma marginalY_mixDensity (δ M y : ℝ) :
    marginalY (mixDensity δ M) y = (1 - δ) * ind 0 y + δ * ind M y := by
  unfold marginalY mixDensity
  have h1 : Integrable (fun x => (1 - δ) * (ind 0 x * ind 0 y)) := by
    have : (fun x => (1 - δ) * (ind 0 x * ind 0 y)) = (fun x => ((1 - δ) * ind 0 y) * ind 0 x) := by
      ext x; ring
    rw [this]
    exact (integrable_ind 0).const_mul _
  have h2 : Integrable (fun x => δ * (ind M x * ind M y)) := by
    have : (fun x => δ * (ind M x * ind M y)) = (fun x => (δ * ind M y) * ind M x) := by
      ext x; ring
    rw [this]
    exact (integrable_ind M).const_mul _
  rw [integral_add h1 h2]
  have hi1 : ∫ x, (1 - δ) * (ind 0 x * ind 0 y) = (1 - δ) * ind 0 y := by
    have : (fun x => (1 - δ) * (ind 0 x * ind 0 y)) = (fun x => ((1 - δ) * ind 0 y) * ind 0 x) := by
      ext x; ring
    rw [this, integral_const_mul, integral_ind, mul_one]
  have hi2 : ∫ x, δ * (ind M x * ind M y) = δ * ind M y := by
    have : (fun x => δ * (ind M x * ind M y)) = (fun x => (δ * ind M y) * ind M x) := by
      ext x; ring
    rw [this, integral_const_mul, integral_ind, mul_one]
  rw [hi1, hi2]

private lemma mi_integrand_mixDensity {δ M : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hM : 2 ≤ M)
    (z : ℝ × ℝ) :
    mixDensity δ M z *
      Real.log (mixDensity δ M z /
        (marginalX (mixDensity δ M) z.1 * marginalY (mixDensity δ M) z.2)) =
      (-(1 - δ) * Real.log (1 - δ)) * (ind 0 z.1 * ind 0 z.2) +
      (-δ * Real.log δ) * (ind M z.1 * ind M z.2) := by
  rw [marginalX_mixDensity, marginalY_mixDensity]
  unfold mixDensity ind
  simp only [zero_add]
  have hdisj : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → t ∉ Set.Icc M (M + 1) := by
    intro t ht1 ht2
    simp only [Set.mem_Icc] at ht1 ht2
    linarith
  by_cases h10 : z.1 ∈ Set.Icc (0 : ℝ) 1
  · have h1M : z.1 ∉ Set.Icc M (M + 1) := hdisj z.1 h10
    by_cases h20 : z.2 ∈ Set.Icc (0 : ℝ) 1
    · have h2M : z.2 ∉ Set.Icc M (M + 1) := hdisj z.2 h20
      have h1d : 1 - δ ≠ 0 := by linarith
      simp only [Set.indicator_of_mem h10, Set.indicator_of_notMem h1M,
        Set.indicator_of_mem h20, Set.indicator_of_notMem h2M, mul_one, mul_zero, add_zero]
      have hdiv : (1 - δ) / ((1 - δ) * (1 - δ)) = (1 - δ)⁻¹ := by field_simp
      rw [hdiv, Real.log_inv]
      ring
    · simp only [Set.indicator_of_notMem h1M, Set.indicator_of_notMem h20,
        mul_zero, zero_mul, add_zero, zero_add]
  · by_cases h1M : z.1 ∈ Set.Icc M (M + 1)
    · by_cases h2M : z.2 ∈ Set.Icc M (M + 1)
      · have h20 : z.2 ∉ Set.Icc (0 : ℝ) 1 := fun h => hdisj z.2 h h2M
        have hd : δ ≠ 0 := ne_of_gt hδ0
        simp only [Set.indicator_of_notMem h10, Set.indicator_of_mem h1M,
          Set.indicator_of_notMem h20, Set.indicator_of_mem h2M, mul_one, mul_zero, zero_add]
        have hdiv : δ / (δ * δ) = δ⁻¹ := by field_simp
        rw [hdiv, Real.log_inv]
        ring
      · simp only [Set.indicator_of_notMem h10, Set.indicator_of_notMem h2M,
          mul_zero, zero_mul, add_zero]
    · simp only [Set.indicator_of_notMem h10, Set.indicator_of_notMem h1M,
        zero_mul, mul_zero, add_zero]

private lemma meanX_mixDensity (δ M : ℝ) : meanX (mixDensity δ M) = 1 / 2 + δ * M := by
  unfold meanX
  have h := integral_mul_mixDensity δ M (f := fun x => x) (g := fun _ => (1 : ℝ))
    continuous_id continuous_const
  simp only [mul_one, one_mul, integral_id_mul_ind, integral_ind] at h
  linarith

private lemma meanY_mixDensity (δ M : ℝ) : meanY (mixDensity δ M) = 1 / 2 + δ * M := by
  unfold meanY
  have h := integral_mul_mixDensity δ M (f := fun _ => (1 : ℝ)) (g := fun y => y)
    continuous_const continuous_id
  simp only [one_mul, integral_id_mul_ind, integral_ind] at h
  linarith

private lemma varX_mixDensity (δ M : ℝ) :
    varX (mixDensity δ M) = 1 / 12 + δ * (1 - δ) * M ^ 2 := by
  unfold varX
  rw [meanX_mixDensity]
  have h := integral_mul_mixDensity δ M
    (f := fun x => (x - (1 / 2 + δ * M)) ^ 2) (g := fun _ => (1 : ℝ))
    (by fun_prop) continuous_const
  simp only [mul_one, one_mul, integral_sub_sq_mul_ind, integral_ind] at h
  linarith

private lemma varY_mixDensity (δ M : ℝ) :
    varY (mixDensity δ M) = 1 / 12 + δ * (1 - δ) * M ^ 2 := by
  unfold varY
  rw [meanY_mixDensity]
  have h := integral_mul_mixDensity δ M
    (f := fun _ => (1 : ℝ)) (g := fun y => (y - (1 / 2 + δ * M)) ^ 2)
    continuous_const (by fun_prop)
  simp only [one_mul, integral_sub_sq_mul_ind, integral_ind] at h
  linarith

private lemma covXY_mixDensity (δ M : ℝ) :
    covXY (mixDensity δ M) = δ * (1 - δ) * M ^ 2 := by
  unfold covXY
  rw [meanX_mixDensity, meanY_mixDensity]
  have h := integral_mul_mixDensity δ M
    (f := fun x => x - (1 / 2 + δ * M)) (g := fun y => y - (1 / 2 + δ * M))
    (by fun_prop) (by fun_prop)
  simp only [integral_sub_mul_ind] at h
  rw [h]
  ring

private lemma mutualInfo_mixDensity {δ M : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hM : 2 ≤ M) :
    mutualInfo (mixDensity δ M) = -(1 - δ) * Real.log (1 - δ) - δ * Real.log δ := by
  unfold mutualInfo
  have hfun : (fun z : ℝ × ℝ =>
      mixDensity δ M z * Real.log (mixDensity δ M z /
        (marginalX (mixDensity δ M) z.1 * marginalY (mixDensity δ M) z.2))) =
      (fun z : ℝ × ℝ =>
        (-(1 - δ) * Real.log (1 - δ)) * (ind 0 z.1 * ind 0 z.2) +
        (-δ * Real.log δ) * (ind M z.1 * ind M z.2)) := by
    ext z; exact mi_integrand_mixDensity hδ0 hδ1 hM z
  rw [hfun, Measure.volume_eq_prod]
  rw [integral_add
    (((integrable_ind 0).mul_prod (integrable_ind 0)).const_mul _)
    (((integrable_ind M).mul_prod (integrable_ind M)).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_prod_mul (ind 0) (ind 0), integral_prod_mul (ind M) (ind M),
    integral_ind, integral_ind]
  ring

private lemma binary_entropy_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < -(1 - δ) * Real.log (1 - δ) - δ * Real.log δ := by
  have h1 : Real.log (1 - δ) < 0 := Real.log_neg (by linarith) (by linarith)
  have h2 : Real.log δ < 0 := Real.log_neg hδ0 hδ1
  nlinarith

private lemma binary_entropy_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    -(1 - δ) * Real.log (1 - δ) - δ * Real.log δ ≤ 3 * Real.sqrt δ := by
  have h1 : -(1 - δ) * Real.log (1 - δ) ≤ δ := by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - δ))
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 1 - δ)
    have hsimp : (1 - δ) * ((1 - δ)⁻¹ - 1) = δ := by
      have : 1 - δ ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have h2 : -δ * Real.log δ ≤ 2 * Real.sqrt δ := by
    have hs : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
    rw [Real.log_inv, Real.log_sqrt (le_of_lt hδ0)] at hlog
    have hlog2 : -Real.log δ ≤ 2 * (Real.sqrt δ)⁻¹ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlog2 (le_of_lt hδ0)
    have hsq : δ * (Real.sqrt δ)⁻¹ = Real.sqrt δ := by
      have hs0 : Real.sqrt δ ≠ 0 := ne_of_gt hs
      calc δ * (Real.sqrt δ)⁻¹
          = Real.sqrt δ * Real.sqrt δ * (Real.sqrt δ)⁻¹ := by
              rw [Real.mul_self_sqrt (le_of_lt hδ0)]
        _ = Real.sqrt δ := by field_simp
    linarith
  have h3 : δ ≤ Real.sqrt δ := by
    have hs : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg δ
    have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt (le_of_lt hδ0)
    have hle1 : Real.sqrt δ ≤ 1 := by
      rw [Real.sqrt_le_one]
      linarith
    nlinarith
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_236505.main := by
  intro r ε hr hε
  let δ : ℝ := min (1 / 2) ((ε / 4) ^ 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (sq_pos_of_pos (by linarith))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ1 : δ < 1 := by linarith
  have hδ_eps : δ ≤ (ε / 4) ^ 2 := min_le_right _ _
  have hprod_pos : 0 < δ * (1 - δ) := mul_pos hδ0 (by linarith)
  let M : ℝ := max 2 (1 + max 0 r / (1 - r) / (δ * (1 - δ)))
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMK : 1 + max 0 r / (1 - r) / (δ * (1 - δ)) ≤ M := le_max_right _ _
  have hdenom_pos : 0 < 1 / 12 + δ * (1 - δ) * M ^ 2 := by positivity
  have hcorr : corr (mixDensity δ M) =
      (δ * (1 - δ) * M ^ 2) / (1 / 12 + δ * (1 - δ) * M ^ 2) := by
    unfold corr
    rw [covXY_mixDensity, varX_mixDensity, varY_mixDensity,
      Real.sqrt_mul_self (le_of_lt hdenom_pos)]
  refine ⟨mixDensity δ M, ?_, ?_, ?_, ?_, ?_⟩
  · have hnonneg : ∀ z, 0 ≤ mixDensity δ M z := by
      intro z
      unfold mixDensity
      exact add_nonneg
        (mul_nonneg (by linarith) (mul_nonneg (ind_nonneg 0 z.1) (ind_nonneg 0 z.2)))
        (mul_nonneg (le_of_lt hδ0) (mul_nonneg (ind_nonneg M z.1) (ind_nonneg M z.2)))
    have hint_p : Integrable (mixDensity δ M) := by
      have h := integrable_mul_mixDensity δ M (f := fun _ => (1 : ℝ)) (g := fun _ => (1 : ℝ))
        continuous_const continuous_const
      simpa only [one_mul] using h
    have hint_one : (∫ z : ℝ × ℝ, mixDensity δ M z) = 1 := by
      have h := integral_mul_mixDensity δ M (f := fun _ => (1 : ℝ)) (g := fun _ => (1 : ℝ))
        continuous_const continuous_const
      simp only [one_mul, integral_ind] at h
      linarith
    have hint_x : Integrable (fun z : ℝ × ℝ => z.1 * mixDensity δ M z) := by
      have h := integrable_mul_mixDensity δ M continuous_id (g := fun _ => (1 : ℝ)) continuous_const
      simpa only [id_eq, mul_one] using h
    have hint_y : Integrable (fun z : ℝ × ℝ => z.2 * mixDensity δ M z) := by
      have h := integrable_mul_mixDensity δ M (f := fun _ => (1 : ℝ)) continuous_const continuous_id
      simpa only [id_eq, one_mul] using h
    have hint_x2 : Integrable (fun z : ℝ × ℝ => z.1 ^ 2 * mixDensity δ M z) := by
      have h := integrable_mul_mixDensity δ M (continuous_pow 2) (g := fun _ => (1 : ℝ)) continuous_const
      simpa only [mul_one] using h
    have hint_y2 : Integrable (fun z : ℝ × ℝ => z.2 ^ 2 * mixDensity δ M z) := by
      have h := integrable_mul_mixDensity δ M (f := fun _ => (1 : ℝ)) continuous_const (continuous_pow 2)
      simpa only [one_mul] using h
    have hint_xy : Integrable (fun z : ℝ × ℝ => z.1 * z.2 * mixDensity δ M z) := by
      simpa only [id_eq] using integrable_mul_mixDensity δ M continuous_id continuous_id
    have hint_mi : Integrable (fun z : ℝ × ℝ =>
        mixDensity δ M z * Real.log (mixDensity δ M z /
          (marginalX (mixDensity δ M) z.1 * marginalY (mixDensity δ M) z.2))) := by
      have hfun : (fun z : ℝ × ℝ =>
          mixDensity δ M z * Real.log (mixDensity δ M z /
            (marginalX (mixDensity δ M) z.1 * marginalY (mixDensity δ M) z.2))) =
          (fun z : ℝ × ℝ =>
            (-(1 - δ) * Real.log (1 - δ)) * (ind 0 z.1 * ind 0 z.2) +
            (-δ * Real.log δ) * (ind M z.1 * ind M z.2)) := by
        ext z; exact mi_integrand_mixDensity hδ0 hδ1 hM2 z
      rw [hfun, Measure.volume_eq_prod]
      exact (((integrable_ind 0).mul_prod (integrable_ind 0)).const_mul _).add
        (((integrable_ind M).mul_prod (integrable_ind M)).const_mul _)
    refine ⟨hnonneg, hint_p, hint_one, hint_x, hint_y, hint_x2, hint_y2, hint_xy, hint_mi, ?_, ?_⟩
    · rw [varX_mixDensity]; exact hdenom_pos
    · rw [varY_mixDensity]; exact hdenom_pos
  · rw [hcorr, lt_div_iff₀ hdenom_pos]
    have hM2_ge : M ≤ M ^ 2 := by nlinarith
    have hK_lt : max 0 r / (1 - r) / (δ * (1 - δ)) < M ^ 2 := by linarith
    have hK2 : max 0 r / (1 - r) < M ^ 2 * (δ * (1 - δ)) := (div_lt_iff₀ hprod_pos).mp hK_lt
    have hK3 : r / (1 - r) < δ * (1 - δ) * M ^ 2 := by
      have : r / (1 - r) ≤ max 0 r / (1 - r) :=
        div_le_div_of_nonneg_right (le_max_right 0 r) (by linarith)
      linarith
    have hK4 : r < δ * (1 - δ) * M ^ 2 * (1 - r) := (div_lt_iff₀ (by linarith)).mp hK3
    nlinarith
  · rw [hcorr, div_lt_one hdenom_pos]
    linarith
  · rw [mutualInfo_mixDensity hδ0 hδ1 hM2]
    exact binary_entropy_pos hδ0 hδ1
  · rw [mutualInfo_mixDensity hδ0 hδ1 hM2]
    have hle := binary_entropy_le hδ0 hδ1
    have hsqrt : Real.sqrt δ ≤ ε / 4 := by
      calc Real.sqrt δ ≤ Real.sqrt ((ε / 4) ^ 2) := Real.sqrt_le_sqrt hδ_eps
        _ = ε / 4 := Real.sqrt_sq (by linarith)
    linarith
