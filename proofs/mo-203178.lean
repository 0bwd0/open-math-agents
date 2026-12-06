import OMAStatements.S_mo_203178
import Mathlib

/-! `K = 20`. Trace bound: with `H t = (2t-1) u(t)^2`, `u(0)^2 + u(1)^2 = ∫₀¹ H'` and
`a H' ≤ 20 (u'^2 + a^2 u^2)` pointwise for `a ≥ 1`. Extension: `u = x E(t) + y E(1-t)` with
`E(t) = sinh(a(1-t)) / sinh a` written with exponentials; `|E| ≤ 2 e^{-at}`,
`|E'| ≤ 4 a e^{-at}` and `∫₀¹ e^{-2at} ≤ 1/(2a)`. -/

namespace OMA.X203178

open Real intervalIntegral

theorem trace (a : ℝ) (ha : 1 ≤ a) (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) :
    a * (u 0 ^ 2 + u 1 ^ 2) ≤ 20 * ∫ t in (0:ℝ)..1, (deriv u t) ^ 2 + (a * u t) ^ 2 := by
  have hd : ∀ t, HasDerivAt u (deriv u t) t := fun t =>
    ((hu.differentiable one_ne_zero) t).hasDerivAt
  have hDc : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have huc : Continuous u := hu.continuous
  have hH : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t => (2 * t - 1) * u t ^ 2)
      (2 * u t ^ 2 + (2 * t - 1) * (2 * u t * deriv u t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
    have h2 : HasDerivAt (fun t => u t ^ 2) (2 * u t * deriv u t) t := by
      exact ((hasDerivAt_pow 2 (u t)).comp t (hd t)).congr_deriv (by simp)
    exact (h1.mul h2).congr_deriv (by ring)
  have hint : IntervalIntegrable
      (fun t => 2 * u t ^ 2 + (2 * t - 1) * (2 * u t * deriv u t)) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun t => 2 * u t ^ 2 + (2 * t - 1) * (2 * u t * deriv u t)).intervalIntegrable _ _
  have hftc := integral_eq_sub_of_hasDerivAt hH hint
  have heq : u 0 ^ 2 + u 1 ^ 2 =
      ∫ t in (0:ℝ)..1, 2 * u t ^ 2 + (2 * t - 1) * (2 * u t * deriv u t) := by
    rw [hftc]; ring
  rw [heq, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact (by fun_prop : Continuous fun t =>
      a * (2 * u t ^ 2 + (2 * t - 1) * (2 * u t * deriv u t))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun t =>
      20 * ((deriv u t) ^ 2 + (a * u t) ^ 2)).intervalIntegrable _ _
  · intro t ht
    obtain ⟨h0, h1⟩ := ht
    have hs : (2 * t - 1) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (deriv u t - a * (2 * t - 1) * u t),
      mul_nonneg (sub_nonneg.2 hs) (sq_nonneg (a * u t)),
      mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ a) (by linarith : (0:ℝ) ≤ a - 1))
        (sq_nonneg (u t)), sq_nonneg (deriv u t), sq_nonneg (a * u t)]

noncomputable def E (a t : ℝ) : ℝ :=
  (exp (-(a * t)) - exp (-(2 * a)) * exp (a * t)) / (1 - exp (-(2 * a)))

noncomputable def E' (a t : ℝ) : ℝ :=
  (-a * exp (-(a * t)) - a * (exp (-(2 * a)) * exp (a * t))) / (1 - exp (-(2 * a)))

theorem hasDerivE (a t : ℝ) : HasDerivAt (E a) (E' a t) t := by
  have h1 : HasDerivAt (fun t => exp (-(a * t))) (exp (-(a * t)) * (-(a * 1))) t :=
    (((hasDerivAt_id t).const_mul a).neg).exp
  have h2 : HasDerivAt (fun t => exp (a * t)) (exp (a * t) * (a * 1)) t :=
    ((hasDerivAt_id t).const_mul a).exp
  have h3 := (h1.sub (h2.const_mul (exp (-(2 * a))))).div_const (1 - exp (-(2 * a)))
  exact h3.congr_deriv (by unfold E'; ring)

theorem contE (a : ℝ) : ContDiff ℝ 1 (E a) := by
  unfold E; fun_prop

theorem exp2 (a : ℝ) (ha : 1 ≤ a) : exp (-(2 * a)) ≤ 1 / 2 := by
  have h1 : exp (-(2 * a)) ≤ exp (-2) := exp_le_exp.mpr (by linarith)
  have h2 : exp (-2) * exp 2 = 1 := by rw [← exp_add]; simp
  have h3 : 3 ≤ exp 2 := by have := add_one_le_exp (2:ℝ); linarith
  have h4 : 0 < exp (-2) := exp_pos _
  nlinarith

theorem bounds (a t : ℝ) (ha : 1 ≤ a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    E a t ^ 2 ≤ 4 * exp (-(2 * a * t)) ∧ E' a t ^ 2 ≤ 16 * a ^ 2 * exp (-(2 * a * t)) := by
  have hc := exp2 a ha
  have hcpos : 0 < 1 - exp (-(2 * a)) := by linarith
  set p := exp (-(a * t)) with hp
  set q := exp (-(2 * a)) * exp (a * t) with hq
  have hp0 : 0 < p := exp_pos _
  have hq0 : 0 ≤ q := by positivity
  have hqp : q ≤ p := by
    rw [hq, hp, ← exp_add]; exact exp_le_exp.mpr (by nlinarith)
  have hpp : exp (-(2 * a * t)) = p ^ 2 := by rw [hp, sq, ← exp_add]; ring_nf
  rw [hpp]
  have hE : E a t = (p - q) / (1 - exp (-(2 * a))) := rfl
  have hE' : E' a t = (-a * p - a * q) / (1 - exp (-(2 * a))) := rfl
  constructor
  · rw [hE, div_pow, div_le_iff₀ (by positivity)]
    have : (1 - exp (-(2 * a))) ^ 2 ≥ 1 / 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 4 * p ^ 2)]
  · rw [hE', div_pow, div_le_iff₀ (by positivity)]
    have : (1 - exp (-(2 * a))) ^ 2 ≥ 1 / 4 := by nlinarith
    have hpq : (-a * p - a * q) ^ 2 ≤ 4 * a ^ 2 * p ^ 2 := by
      have : (-a * p - a * q) ^ 2 = a ^ 2 * (p + q) ^ 2 := by ring
      rw [this]
      have : (p + q) ^ 2 ≤ (2 * p) ^ 2 := by nlinarith
      nlinarith [sq_nonneg a]
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 16 * a ^ 2 * p ^ 2)]

theorem intexp (a : ℝ) (ha : 1 ≤ a) :
    (∫ t in (0:ℝ)..1, exp (-(2 * a * t))) ≤ 1 / (2 * a) ∧
      (∫ t in (0:ℝ)..1, exp (-(2 * a * (1 - t)))) ≤ 1 / (2 * a) := by
  have ha0 : 0 < a := by linarith
  have hF : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t => -exp (-(2 * a * t)) / (2 * a))
      (exp (-(2 * a * t))) t := by
    intro t _
    have h : HasDerivAt (fun t : ℝ => -(2 * a * t)) (-(2 * a)) t := by
      exact ((hasDerivAt_id' t).const_mul (2 * a)).neg.congr_deriv (by ring)
    exact (h.exp.neg.div_const (2 * a)).congr_deriv (by field_simp)
  have hG : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t => exp (-(2 * a * (1 - t))) / (2 * a))
      (exp (-(2 * a * (1 - t)))) t := by
    intro t _
    have h : HasDerivAt (fun t : ℝ => -(2 * a * (1 - t))) (2 * a) t := by
      exact (((hasDerivAt_id' t).const_sub 1).const_mul (2 * a)).neg.congr_deriv (by ring)
    exact (h.exp.div_const (2 * a)).congr_deriv (by field_simp)
  rw [integral_eq_sub_of_hasDerivAt hF ((by fun_prop : Continuous fun t =>
      exp (-(2 * a * t))).intervalIntegrable _ _),
    integral_eq_sub_of_hasDerivAt hG ((by fun_prop : Continuous fun t =>
      exp (-(2 * a * (1 - t)))).intervalIntegrable _ _)]
  have h1 : 0 < exp (-(2 * a * 1)) := exp_pos _
  have h2 : 0 < exp (-(2 * a * (1 - 1))) := exp_pos _
  constructor
  · simp only [mul_zero, neg_zero, exp_zero]
    rw [div_sub_div_same, div_le_div_iff_of_pos_right (by positivity)]
    linarith
  · simp only [sub_zero, mul_one, sub_self, mul_zero, neg_zero, exp_zero]
    rw [div_sub_div_same, div_le_div_iff_of_pos_right (by positivity)]
    have := exp_pos (-(2 * a))
    linarith

theorem extension (a x y : ℝ) (ha : 1 ≤ a) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 1 u ∧ u 0 = x ∧ u 1 = y ∧
      (∫ t in (0:ℝ)..1, (deriv u t) ^ 2 + (a * u t) ^ 2) ≤ 20 * (a * (x ^ 2 + y ^ 2)) := by
  have hc := exp2 a ha
  have hcne : 1 - exp (-(2 * a)) ≠ 0 := by linarith
  have hE0 : E a 0 = 1 := by
    unfold E; simp only [mul_zero, neg_zero, exp_zero, mul_one]; field_simp
  have hE1 : E a 1 = 0 := by
    unfold E; rw [mul_one, ← exp_add]
    first | (ring_nf; done) | (ring_nf; simp) | simp
  refine ⟨fun t => x * E a t + y * E a (1 - t), ?_, ?_, ?_, ?_⟩
  · have := contE a
    fun_prop
  · simp [hE0, hE1]
  · simp [hE0, hE1]
  · have hD : ∀ t, deriv (fun t => x * E a t + y * E a (1 - t)) t =
        x * E' a t - y * E' a (1 - t) := by
      intro t
      have h1 := (hasDerivE a t).const_mul x
      have h2 : HasDerivAt (fun t => E a (1 - t)) (E' a (1 - t) * (-1)) t := by
        exact (hasDerivE a (1 - t)).comp t ((hasDerivAt_id' t).const_sub 1)
      exact ((h1.add (h2.const_mul y)).congr_deriv (by ring)).deriv
    simp only [hD]
    obtain ⟨i1, i2⟩ := intexp a ha
    have hE'c : Continuous (E' a) := by unfold E'; fun_prop
    have hEc : Continuous (E a) := (contE a).continuous
    calc (∫ t in (0:ℝ)..1, (x * E' a t - y * E' a (1 - t)) ^ 2 +
            (a * (x * E a t + y * E a (1 - t))) ^ 2)
        ≤ ∫ t in (0:ℝ)..1, (40 * a ^ 2 * x ^ 2) * exp (-(2 * a * t)) +
            (40 * a ^ 2 * y ^ 2) * exp (-(2 * a * (1 - t))) := by
          apply intervalIntegral.integral_mono_on zero_le_one
          · exact (by fun_prop : Continuous fun t => (x * E' a t - y * E' a (1 - t)) ^ 2 +
              (a * (x * E a t + y * E a (1 - t))) ^ 2).intervalIntegrable _ _
          · exact (by fun_prop : Continuous fun t => (40 * a ^ 2 * x ^ 2) * exp (-(2 * a * t)) +
              (40 * a ^ 2 * y ^ 2) * exp (-(2 * a * (1 - t)))).intervalIntegrable _ _
          · intro t ht
            obtain ⟨ht0, ht1⟩ := ht
            obtain ⟨b1, b2⟩ := bounds a t ha ht0 ht1
            obtain ⟨b3, b4⟩ := bounds a (1 - t) ha (by linarith) (by linarith)
            have hx2 := sq_nonneg x
            have hy2 := sq_nonneg y
            have k1 : (x * E' a t - y * E' a (1 - t)) ^ 2 ≤
                2 * x ^ 2 * E' a t ^ 2 + 2 * y ^ 2 * E' a (1 - t) ^ 2 := by
              nlinarith [sq_nonneg (x * E' a t + y * E' a (1 - t))]
            have k2 : (a * (x * E a t + y * E a (1 - t))) ^ 2 ≤
                2 * a ^ 2 * x ^ 2 * E a t ^ 2 + 2 * a ^ 2 * y ^ 2 * E a (1 - t) ^ 2 := by
              nlinarith [sq_nonneg (a * (x * E a t - y * E a (1 - t)))]
            have m1 := mul_le_mul_of_nonneg_left b1 (by positivity : (0:ℝ) ≤ 2 * a ^ 2 * x ^ 2)
            have m2 := mul_le_mul_of_nonneg_left b2 (by positivity : (0:ℝ) ≤ 2 * x ^ 2)
            have m3 := mul_le_mul_of_nonneg_left b3 (by positivity : (0:ℝ) ≤ 2 * a ^ 2 * y ^ 2)
            have m4 := mul_le_mul_of_nonneg_left b4 (by positivity : (0:ℝ) ≤ 2 * y ^ 2)
            nlinarith
      _ = (40 * a ^ 2 * x ^ 2) * (∫ t in (0:ℝ)..1, exp (-(2 * a * t))) +
            (40 * a ^ 2 * y ^ 2) * (∫ t in (0:ℝ)..1, exp (-(2 * a * (1 - t)))) := by
          rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
          · exact (by fun_prop : Continuous fun t =>
              (40 * a ^ 2 * x ^ 2) * exp (-(2 * a * t))).intervalIntegrable _ _
          · exact (by fun_prop : Continuous fun t =>
              (40 * a ^ 2 * y ^ 2) * exp (-(2 * a * (1 - t)))).intervalIntegrable _ _
      _ ≤ (40 * a ^ 2 * x ^ 2) * (1 / (2 * a)) + (40 * a ^ 2 * y ^ 2) * (1 / (2 * a)) := by
          gcongr
      _ = 20 * (a * (x ^ 2 + y ^ 2)) := by
          field_simp; ring

end OMA.X203178

open OMA.X203178 in
theorem OMA.solution : type_of% @OMA.S_mo_203178.main := by
  refine ⟨20, by norm_num, fun n a ha => ⟨fun u hu => ?_, fun x y => ?_⟩⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => trace (a j) (ha j) (u j) (hu j)
  · choose u hu h0 h1 hb using fun j => extension (a j) (x j) (y j) (ha j)
    refine ⟨u, fun j => ⟨hu j, h0 j, h1 j⟩, ?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hb j
