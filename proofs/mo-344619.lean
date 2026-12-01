import OMAStatements.S_mo_344619
import Mathlib

/-!
# MathOverflow 344619: the displayed tail bound fails under the MGF assumption alone

We refute `∃ C > 0, BoundWith C`. Fix `C > 0`, let `K = ∫ |g| dγ` for the standard Gaussian
`γ` on `ℝ`, put `q = C (2K + 4) + 2`, `δ = 1 / q⁴`, `p = 2δ`, `s = 2 / q²` (so `s² = 2p`).

Take `E = ℝ` with the Euclidean norm as `N` (so the dual ball is `[-1, 1]`), and the random
variable `Z` on `Fin 3` taking the values `1, -1, 0` with probabilities `p, p, 1 - 2p`.
Then `Z` is centered, satisfies the sub-Gaussian MGF bound (since `cosh u ≤ exp (u² / 2)`),
and its covariance root is `B = s • id`. The width is at most `s K`, the projected `L²` size is
at most `s`, and `√(log (1/δ)) ≤ 2q`, so the right-hand side is `< 1`. Hence the event in the
bound is contained in `{Z = 0}`, of probability `1 - 2p < 1 - δ`.
-/

namespace OMA.S_mo_344619.Disproof

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

lemma inner_real (x y : ℝ) : ⟪x, y⟫ = x * y := by
  rw [RCLike.inner_apply]; simp [mul_comm]

/-- Weights `p, p, 1 - 2p`. -/
noncomputable def w (p : ℝ) : Fin 3 → ℝ≥0∞ :=
  fun i => if i = 2 then ENNReal.ofReal (1 - 2 * p) else ENNReal.ofReal p

lemma w_sum {p : ℝ} (hp : 0 ≤ p) (hp2 : 2 * p ≤ 1) : ∑ i, w p i = 1 := by
  simp only [w, Fin.sum_univ_three]
  simp only [show ((0 : Fin 3) = 2) ↔ False by decide, show ((1 : Fin 3) = 2) ↔ False by decide,
    if_false, if_true]
  rw [← ENNReal.ofReal_add hp hp, ← ENNReal.ofReal_add (by linarith) (by linarith),
    show p + p + (1 - 2 * p) = 1 by ring, ENNReal.ofReal_one]

/-- The three-point probability measure. -/
noncomputable def μ (p : ℝ) (hp : 0 ≤ p) (hp2 : 2 * p ≤ 1) : Measure (Fin 3) :=
  (PMF.ofFintype (w p) (w_sum hp hp2)).toMeasure

instance {p : ℝ} {hp : 0 ≤ p} {hp2 : 2 * p ≤ 1} : IsProbabilityMeasure (μ p hp hp2) := by
  unfold μ; infer_instance

lemma μ_singleton {p : ℝ} {hp : 0 ≤ p} {hp2 : 2 * p ≤ 1} (i : Fin 3) :
    μ p hp hp2 {i} = w p i := by
  rw [μ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.ofFintype_apply]

lemma integral_three {p : ℝ} {hp : 0 ≤ p} {hp2 : 2 * p ≤ 1} (f : Fin 3 → ℝ) :
    ∫ ω, f ω ∂(μ p hp hp2) = p * f 0 + p * f 1 + (1 - 2 * p) * f 2 := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
  simp only [Measure.real, μ_singleton, w, smul_eq_mul]
  simp only [show ((0 : Fin 3) = 2) ↔ False by decide, show ((1 : Fin 3) = 2) ↔ False by decide,
    if_false, if_true]
  rw [ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal (by linarith)]

/-- The random variable: `1, -1, 0`. -/
noncomputable def Z : Fin 3 → ℝ := fun i => if i = 0 then 1 else if i = 1 then -1 else 0

lemma Z0 : Z 0 = 1 := by simp [Z]
lemma Z1 : Z 1 = -1 := by simp [Z]
lemma Z2 : Z 2 = 0 := by
  simp only [Z, show ((2 : Fin 3) = 0) ↔ False by decide, show ((2 : Fin 3) = 1) ↔ False by decide,
    if_false]

end OMA.S_mo_344619.Disproof

open MeasureTheory ProbabilityTheory Set OMA.S_mo_344619 OMA.S_mo_344619.Disproof
open scoped ENNReal RealInnerProductSpace

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344619.main) := by
  rintro ⟨C, hC, hB⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∫ g, |g| ∂(stdGaussian ℝ) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ integral_nonneg (fun _ => abs_nonneg _)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = C * (2 * K + 4) + 2 := ⟨_, rfl⟩
  have hq2 : 2 ≤ q := by rw [hq]; nlinarith [mul_nonneg hC.le hK0]
  have hq0 : 0 < q := by linarith
  have hq4 : 16 ≤ q ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hq2 4
    norm_num at this; linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / q ^ 4 := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδq : δ * q ^ 4 = 1 := by rw [hδ]; field_simp
  have hδ1 : δ < 1 := by nlinarith
  have h4δ : 4 * δ ≤ 1 := by nlinarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 2 * δ := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; linarith
  have hp2 : 2 * p ≤ 1 := by rw [hp]; linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 / q ^ 2 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs2 : s ^ 2 = 2 * p := by rw [hs, hp, hδ]; field_simp; try ring
  set B : ℝ →L[ℝ] ℝ := s • ContinuousLinearMap.id ℝ ℝ with hBdef
  have hBapp : ∀ t, B t = s * t := fun t => by simp [hBdef]
  -- hypotheses of the bound
  have hN : ∀ x : ℝ, normSeminorm ℝ ℝ x = 0 → x = 0 := fun x hx => by simpa using hx
  have hmeas : Measurable Z := measurable_of_countable Z
  have hint : Integrable Z (μ p hp0 hp2) := Integrable.of_finite
  have hmean : ∫ ω, Z ω ∂(μ p hp0 hp2) = 0 := by
    rw [integral_three, Z0, Z1, Z2]; ring
  have hmgf : MGFBound (μ p hp0 hp2) Z := by
    intro lam z
    refine ⟨Integrable.of_finite, ?_⟩
    rw [integral_three]
    simp only [Z0, Z1, Z2, inner_real]
    have e1 : lam * (1 * z) = lam * z := by ring
    have e2 : lam * (-1 * z) = -(lam * z) := by ring
    have e3 : lam * (0 * z) = 0 := by ring
    rw [e1, e2, e3, Real.exp_zero, Real.norm_eq_abs, sq_abs,
      show lam ^ 2 * z ^ 2 / 2 = (lam * z) ^ 2 / 2 by ring]
    have hc := Real.cosh_le_exp_half_sq (lam * z)
    rw [Real.cosh_eq] at hc
    have hE : 1 ≤ Real.exp ((lam * z) ^ 2 / 2) := Real.one_le_exp (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hc hp0, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * p)
      (by linarith : (0 : ℝ) ≤ Real.exp ((lam * z) ^ 2 / 2) - 1)]
  have hcov : IsCovarianceRoot (μ p hp0 hp2) Z B := by
    refine ⟨ContinuousLinearMap.isPositive_id.smul_of_nonneg hs0, fun x y => ?_⟩
    rw [integral_three]
    simp only [Z0, Z1, Z2, inner_real, hBapp]
    linear_combination (x * y) * hs2
  have key := hB (Fin 3) ℝ (μ p hp0 hp2) Z (normSeminorm ℝ ℝ) B hN hmeas hint hmean hmgf hcov
    δ hδpos hδ1
  -- the dual ball
  set D := dualBall (normSeminorm ℝ ℝ) with hD
  have h1D : (1 : ℝ) ∈ D := by
    intro x hx
    simp only [coe_normSeminorm, Real.norm_eq_abs] at hx
    simpa [inner_real] using hx
  have hm1D : (-1 : ℝ) ∈ D := by
    intro x hx
    simp only [coe_normSeminorm, Real.norm_eq_abs] at hx
    simpa [inner_real] using hx
  have hDle : ∀ t ∈ D, |t| ≤ 1 := by
    intro t ht
    simpa [inner_real] using ht 1 (by simp)
  have hbdd : ∀ x : ℝ, BddAbove ((fun t => ⟪x, t⟫) '' D) := by
    intro x
    refine ⟨|x|, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    simp only [inner_real]
    calc x * t ≤ |x * t| := le_abs_self _
      _ = |x| * |t| := abs_mul _ _
      _ ≤ |x| * 1 := by gcongr; exact hDle t ht
      _ = |x| := mul_one _
  have h_one : 1 ≤ supportValue D 1 :=
    le_csSup (hbdd 1) ⟨1, h1D, by simp [inner_real]⟩
  have h_mone : 1 ≤ supportValue D (-1) :=
    le_csSup (hbdd (-1)) ⟨-1, hm1D, by simp [inner_real]⟩
  -- width bound
  have hpt : ∀ g : ℝ, supportValue (B '' D) g ≤ s * |g| := by
    intro g
    apply csSup_le ((Set.Nonempty.image _ ⟨1, h1D⟩).image _)
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    simp only [inner_real, hBapp]
    calc g * (s * t) = s * (g * t) := by ring
      _ ≤ s * (|g| * |t|) := by
          apply mul_le_mul_of_nonneg_left _ hs0
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ s * (|g| * 1) := by gcongr; exact hDle t ht
      _ = s * |g| := by ring
  have hwidth : width B D ≤ s * K := by
    unfold width
    by_cases hi : Integrable (fun g => supportValue (B '' D) g) (stdGaussian ℝ)
    · calc ∫ g, supportValue (B '' D) g ∂(stdGaussian ℝ)
          ≤ ∫ g, s * |g| ∂(stdGaussian ℝ) :=
            integral_mono hi ((IsGaussian.integrable_fun_id).abs.const_mul s) hpt
        _ = s * K := by rw [integral_const_mul, hK]
    · rw [integral_undef hi]; exact mul_nonneg hs0 hK0
  -- projected L2 bound
  have hL2 : projectedL2 (μ p hp0 hp2) Z D ≤ s := by
    unfold projectedL2
    apply csSup_le (Set.Nonempty.image _ ⟨1, h1D⟩)
    rintro _ ⟨t, ht, rfl⟩
    have hI : ∫ ω, ⟪Z ω, t⟫ ^ 2 ∂(μ p hp0 hp2) = s ^ 2 * t ^ 2 := by
      rw [integral_three]
      simp only [Z0, Z1, Z2, inner_real]
      linear_combination (-(t ^ 2)) * hs2
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [hDle t ht, abs_nonneg t, sq_abs t]
    simp only
    rw [hI]
    calc Real.sqrt (s ^ 2 * t ^ 2) ≤ Real.sqrt (s ^ 2) :=
          Real.sqrt_le_sqrt (mul_le_of_le_one_right (sq_nonneg s) ht2)
      _ = s := Real.sqrt_sq hs0
  have hL2nn : 0 ≤ projectedL2 (μ p hp0 hp2) Z D := by
    unfold projectedL2
    apply Real.sSup_nonneg
    rintro _ ⟨t, _, rfl⟩
    exact Real.sqrt_nonneg _
  -- log bound
  have hlog : Real.sqrt (Real.log (1 / δ)) ≤ 2 * q := by
    have h1δ : 1 / δ = q ^ 4 := by rw [hδ, one_div_one_div]
    rw [h1δ, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hq0
    calc Real.sqrt (((4 : ℕ) : ℝ) * Real.log q) ≤ Real.sqrt ((2 * q) ^ 2) :=
          Real.sqrt_le_sqrt (by push_cast; nlinarith)
      _ = 2 * q := Real.sqrt_sq (by linarith)
  -- the right-hand side is < 1
  have hR : C * (width B D + Real.sqrt (Real.log (1 / δ)) * projectedL2 (μ p hp0 hp2) Z D) < 1 := by
    have h1 : width B D + Real.sqrt (Real.log (1 / δ)) * projectedL2 (μ p hp0 hp2) Z D ≤
        s * K + 2 * q * s := by
      have := mul_le_mul hlog hL2 hL2nn (by linarith)
      linarith
    have h2 : C * (s * K + 2 * q * s) < 1 := by
      rw [hs, show C * (2 / q ^ 2 * K + 2 * q * (2 / q ^ 2)) = (C * (2 * K + 4 * q)) / q ^ 2 by
        field_simp; ring]
      rw [div_lt_one (by positivity)]
      have hq' : q * (q - C * (2 * K + 4)) = 2 * q := by rw [hq]; ring
      nlinarith [mul_nonneg (mul_nonneg hC.le hK0) (by linarith : (0 : ℝ) ≤ q - 1)]
    calc _ ≤ C * (s * K + 2 * q * s) := mul_le_mul_of_nonneg_left h1 hC.le
      _ < 1 := h2
  -- the event is contained in {2}
  have hcases : ∀ ω : Fin 3, ω = 0 ∨ ω = 1 ∨ ω = 2 := by decide
  have hsub : {ω | supportValue D (Z ω) ≤
      C * (width B D + Real.sqrt (Real.log (1 / δ)) * projectedL2 (μ p hp0 hp2) Z D)} ⊆
      ({2} : Set (Fin 3)) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    rw [Set.mem_singleton_iff]
    rcases hcases ω with rfl | rfl | rfl
    · rw [Z0] at hω; linarith
    · rw [Z1] at hω; linarith
    · rfl
  have hmono := le_trans key (measure_mono hsub)
  rw [μ_singleton] at hmono
  simp only [w, if_true] at hmono
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at hmono
  linarith
