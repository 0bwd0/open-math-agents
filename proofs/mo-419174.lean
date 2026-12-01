import OMAStatements.S_mo_419174
import Mathlib

open OMA.S_mo_419174
open MeasureTheory

private lemma sum_card_Ioi_fin (N : ℕ) :
    ∑ i : Fin N, (Finset.Ioi i).card = N * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (Finset.Ioi (0 : Fin (N + 1))).card = N := by
      have hsub : Finset.Ioi (0 : Fin (N + 1)) = Finset.univ.map (Fin.succEmb N) := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, true_and, Fin.coe_succEmb]
        constructor
        · intro hj
          rcases Fin.exists_succ_eq.mpr (ne_of_gt hj) with ⟨k, rfl⟩
          exact ⟨k, rfl⟩
        · rintro ⟨k, rfl⟩
          exact Fin.succ_pos k
      rw [hsub, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hsucc : ∑ i : Fin N, (Finset.Ioi i.succ).card = ∑ i : Fin N, (Finset.Ioi i).card := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Fin.map_succEmb_Ioi i, Finset.card_map]
    rw [h0, hsucc, ih]
    rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
    · have h1 : (2 * k) * (2 * k - 1) / 2 = k * (2 * k - 1) := by
        rw [show 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) by ring, Nat.mul_div_right _ (by omega)]
      have h2 : (2 * k + 1) * (2 * k + 1 - 1) / 2 = (2 * k + 1) * k := by
        rw [show 2 * k + 1 - 1 = 2 * k by omega,
          show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring,
          Nat.mul_div_right _ (by omega)]
      rw [h1, h2]
      rcases k with _ | k
      · simp
      · have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [hsub]
        ring
    · have h1 : (2 * k + 1) * (2 * k + 1 - 1) / 2 = (2 * k + 1) * k := by
        rw [show 2 * k + 1 - 1 = 2 * k by omega,
          show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring,
          Nat.mul_div_right _ (by omega)]
      have h2 : (2 * k + 1 + 1) * (2 * k + 1 + 1 - 1) / 2 = (k + 1) * (2 * k + 1) := by
        rw [show 2 * k + 1 + 1 - 1 = 2 * k + 1 by omega,
          show (2 * k + 1 + 1) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) by ring,
          Nat.mul_div_right _ (by omega)]
      rw [h1, h2]
      ring

private lemma vandermondeProd_eq_det {N : ℕ} (x : Fin N → ℝ) :
    vandermondeProd x = (-1 : ℝ) ^ (N * (N - 1) / 2) * (Matrix.vandermonde x).det := by
  unfold vandermondeProd
  rw [Matrix.det_vandermonde]
  have h1 : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x i - x j)) =
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((-1 : ℝ) * (x j - x i)) := by
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring
  rw [h1]
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin]

private lemma integrable_pow_mul_exp_neg_half_sq (m : ℕ) :
    Integrable (fun x : ℝ => x ^ m * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
  have hbound : ∀ x : ℝ, ‖x ^ m * Real.exp (-(1 / 2 : ℝ) * x ^ 2)‖ ≤
      (1 + 4 ^ m * (m.factorial : ℝ)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    intro x
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    have hpow : |x| ^ m ≤ 1 + |x| ^ (2 * m) := by
      rcases le_or_gt |x| 1 with hx | hx
      · exact le_add_of_le_of_nonneg (pow_le_one₀ (abs_nonneg x) hx) (by positivity)
      · exact le_add_of_nonneg_of_le zero_le_one (pow_le_pow_right₀ hx.le (by omega))
    have hexp_bound : |x| ^ (2 * m) ≤ 4 ^ m * (m.factorial : ℝ) * Real.exp (x ^ 2 / 4) := by
      have h1 : (x ^ 2 / 4) ^ m / (m.factorial : ℝ) ≤ Real.exp (x ^ 2 / 4) :=
        Real.pow_div_factorial_le_exp (x ^ 2 / 4) (by positivity) m
      have h2 : |x| ^ (2 * m) = 4 ^ m * (x ^ 2 / 4) ^ m := by
        rw [pow_mul, sq_abs]
        have : (4 : ℝ) ^ m * (x ^ 2 / 4) ^ m = (4 * (x ^ 2 / 4)) ^ m := by rw [mul_pow]
        rw [this]
        congr 1
        ring
      rw [h2]
      have hm : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
      nlinarith [(div_le_iff₀ hm).mp h1, show (0 : ℝ) ≤ 4 ^ m by positivity]
    have hexp1 : Real.exp (-(1 / 2 : ℝ) * x ^ 2) ≤ Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg x]
    have hexp2 : Real.exp (x ^ 2 / 4) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) =
        Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc |x| ^ m * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
        ≤ (1 + 4 ^ m * (m.factorial : ℝ) * Real.exp (x ^ 2 / 4)) *
            Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
          gcongr
          linarith
      _ = Real.exp (-(1 / 2 : ℝ) * x ^ 2) +
            4 ^ m * (m.factorial : ℝ) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
          rw [add_mul, mul_assoc, hexp2, one_mul]
      _ ≤ Real.exp (-(1 / 4 : ℝ) * x ^ 2) +
            4 ^ m * (m.factorial : ℝ) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
          gcongr
      _ = (1 + 4 ^ m * (m.factorial : ℝ)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by ring
  refine Integrable.mono' ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _)
    ?_ (Filter.Eventually.of_forall hbound)
  exact ((continuous_pow m).mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable

private lemma integral_pow_mul_exp_neg_half_sq (m : ℕ) :
    (∫ x : ℝ, x ^ m * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
      if Even m then (Nat.doubleFactorial (m - 1) : ℝ) * Real.sqrt (2 * Real.pi) else 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [if_pos (even_two_mul k)]
      rcases k with _ | k
      · simp only [mul_zero, pow_zero, one_mul, Nat.zero_sub]
        rw [integral_gaussian (1 / 2 : ℝ)]
        have hdf0 : Nat.doubleFactorial 0 = 1 := rfl
        rw [hdf0, Nat.cast_one, one_mul]
        congr 1
        ring
      · have h_ibp :
            (∫ x : ℝ, x ^ (2 * (k + 1)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
              (2 * k + 1 : ℝ) * ∫ x : ℝ, x ^ (2 * k) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
          let u : ℝ → ℝ := fun x => x ^ (2 * k + 1)
          let u' : ℝ → ℝ := fun x => (2 * k + 1 : ℝ) * x ^ (2 * k)
          let v : ℝ → ℝ := fun x => -Real.exp (-(1 / 2 : ℝ) * x ^ 2)
          let v' : ℝ → ℝ := fun x => x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
          have hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x := fun x _ => by
            simpa [u, u'] using (hasDerivAt_pow (2 * k + 1) x)
          have hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x := fun x _ => by
            have hd : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t ^ 2) (-x) x := by
              simpa using ((hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ)))
            simpa [v, v', mul_comm] using (hd.exp.fun_neg)
          have huv' : Integrable (u * v') := by
            have : u * v' = fun x : ℝ => x ^ (2 * (k + 1)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
              ext x; simp [u, v']; ring
            rw [this]
            exact integrable_pow_mul_exp_neg_half_sq (2 * (k + 1))
          have hu'v : Integrable (u' * v) := by
            have : u' * v = fun x : ℝ =>
                -(2 * k + 1 : ℝ) * (x ^ (2 * k) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
              ext x; simp [u', v]; ring
            rw [this]
            exact (integrable_pow_mul_exp_neg_half_sq (2 * k)).const_mul _
          have huv : Integrable (u * v) := by
            have : u * v = fun x : ℝ =>
                -(x ^ (2 * k + 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
              ext x; simp [u, v]
            rw [this]
            exact (integrable_pow_mul_exp_neg_half_sq (2 * k + 1)).neg
          have h := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
          have h1 : (∫ x : ℝ, u x * v' x) =
              ∫ x : ℝ, x ^ (2 * (k + 1)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            simp [u, v']; ring
          have h2 : -(∫ x : ℝ, u' x * v x) =
              (2 * k + 1 : ℝ) * ∫ x : ℝ, x ^ (2 * k) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
            rw [← integral_neg]
            have : (fun x : ℝ => -(u' x * v x)) = fun x : ℝ =>
                (2 * k + 1 : ℝ) * (x ^ (2 * k) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
              ext x; simp [u', v]; ring
            rw [this, integral_const_mul]
          linarith [h, h1, h2]
        rw [h_ibp, ih (2 * k) (by omega), if_pos (even_two_mul k)]
        have hdf : Nat.doubleFactorial (2 * (k + 1) - 1) =
            (2 * k + 1) * Nat.doubleFactorial (2 * k - 1) := by
          rcases k with _ | k
          · simp
          · have hsub : 2 * (k + 1 + 1) - 1 = (2 * (k + 1) - 1) + 2 := by omega
            rw [hsub, Nat.doubleFactorial_add_two]
            have : (2 * (k + 1) - 1) + 2 = 2 * (k + 1) + 1 := by omega
            rw [this]
        rw [hdf, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        ring
    · rw [if_neg (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩)]
      have hneg : (∫ x : ℝ, (-x) ^ (2 * k + 1) * Real.exp (-(1 / 2 : ℝ) * (-x) ^ 2)) =
          ∫ x : ℝ, x ^ (2 * k + 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) :=
        integral_neg_eq_self (fun x : ℝ => x ^ (2 * k + 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume
      have hodd : (∫ x : ℝ, (-x) ^ (2 * k + 1) * Real.exp (-(1 / 2 : ℝ) * (-x) ^ 2)) =
          -(∫ x : ℝ, x ^ (2 * k + 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
        rw [← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        have : (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := Odd.neg_pow ⟨k, rfl⟩ x
        rw [this, neg_sq]
        ring
      linarith

private lemma gauss_complete_square {a b : ℝ} (ha : 0 < a) (x : ℝ) :
    -(1 / 2 : ℝ) * a * x ^ 2 + b * x =
      b ^ 2 / (2 * a) + -(1 / 2 : ℝ) * (Real.sqrt a * (x - b / a)) ^ 2 := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hsq_a : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
  rw [mul_pow, hsq_a]
  field_simp [ha0]
  ring

private lemma integrable_gauss_monomial {a b : ℝ} (ha : 0 < a) (j : ℕ) :
    Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * a * x ^ 2 + b * x) * x ^ j) := by
  have hsq : ∀ x : ℝ, Real.exp (-(1 / 2 : ℝ) * a * x ^ 2 + b * x) * x ^ j =
      Real.exp (b ^ 2 / (2 * a)) *
        ((Real.sqrt a * (x - b / a) / Real.sqrt a + b / a) ^ j *
          Real.exp (-(1 / 2 : ℝ) * (Real.sqrt a * (x - b / a)) ^ 2)) := by
    intro x
    have hsa : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
    have hx : Real.sqrt a * (x - b / a) / Real.sqrt a + b / a = x := by
      rw [mul_div_cancel_left₀ _ hsa]; ring
    rw [hx, mul_comm (x ^ j), ← mul_assoc, ← Real.exp_add, gauss_complete_square ha x]
  simp_rw [hsq]
  apply Integrable.const_mul
  have hsum_int : Integrable (fun y : ℝ => (y / Real.sqrt a + b / a) ^ j *
      Real.exp (-(1 / 2 : ℝ) * y ^ 2)) := by
    have hexp : (fun y : ℝ => (y / Real.sqrt a + b / a) ^ j * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) =
        fun y : ℝ => ∑ m ∈ Finset.range (j + 1),
          ((Nat.choose j m : ℝ) * (Real.sqrt a)⁻¹ ^ m * (b / a) ^ (j - m)) *
            (y ^ m * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) := by
      ext y
      rw [add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [div_eq_mul_inv, mul_pow]
      ring
    rw [hexp]
    exact integrable_finsetSum _ fun m _ =>
      (integrable_pow_mul_exp_neg_half_sq m).const_mul _
  have hcomp_mul := hsum_int.comp_mul_left' (ne_of_gt (Real.sqrt_pos.mpr ha))
  exact hcomp_mul.comp_sub_right (b / a)

private lemma integral_gauss_monomial {a b : ℝ} (ha : 0 < a) (j : ℕ) :
    (∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * a * x ^ 2 + b * x) * x ^ j) =
      Real.sqrt (2 * Real.pi / a) * Real.exp (b ^ 2 / (2 * a)) *
        ∑ r ∈ Finset.range (j / 2 + 1),
          ((Nat.choose j (2 * r) * Nat.doubleFactorial (2 * r - 1) : ℕ) : ℝ) *
            a⁻¹ ^ r * (b / a) ^ (j - 2 * r) := by
  have hsa : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
  have hsq : ∀ x : ℝ, Real.exp (-(1 / 2 : ℝ) * a * x ^ 2 + b * x) * x ^ j =
      Real.exp (b ^ 2 / (2 * a)) *
        ((Real.sqrt a * (x - b / a) / Real.sqrt a + b / a) ^ j *
          Real.exp (-(1 / 2 : ℝ) * (Real.sqrt a * (x - b / a)) ^ 2)) := by
    intro x
    have hx : Real.sqrt a * (x - b / a) / Real.sqrt a + b / a = x := by
      rw [mul_div_cancel_left₀ _ hsa]; ring
    rw [hx, mul_comm (x ^ j), ← mul_assoc, ← Real.exp_add, gauss_complete_square ha x]
  simp_rw [hsq, integral_const_mul]
  rw [integral_sub_right_eq_self (fun t : ℝ => (Real.sqrt a * t / Real.sqrt a + b / a) ^ j *
      Real.exp (-(1 / 2 : ℝ) * (Real.sqrt a * t) ^ 2)) (b / a)]
  rw [Measure.integral_comp_mul_left (fun y : ℝ => (y / Real.sqrt a + b / a) ^ j *
      Real.exp (-(1 / 2 : ℝ) * y ^ 2)) (Real.sqrt a)]
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ha))]
  have hexp : (fun y : ℝ => (y / Real.sqrt a + b / a) ^ j * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) =
      fun y : ℝ => ∑ m ∈ Finset.range (j + 1),
        ((Nat.choose j m : ℝ) * (Real.sqrt a)⁻¹ ^ m * (b / a) ^ (j - m)) *
          (y ^ m * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) := by
    ext y
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [div_eq_mul_inv, mul_pow]
    ring
  rw [hexp, integral_finsetSum _ (fun m _ => (integrable_pow_mul_exp_neg_half_sq m).const_mul _)]
  simp_rw [integral_const_mul, integral_pow_mul_exp_neg_half_sq]
  have hsum_even :
      (∑ m ∈ Finset.range (j + 1),
        ((Nat.choose j m : ℝ) * (Real.sqrt a)⁻¹ ^ m * (b / a) ^ (j - m)) *
          if Even m then (Nat.doubleFactorial (m - 1) : ℝ) * Real.sqrt (2 * Real.pi) else 0) =
      Real.sqrt (2 * Real.pi) *
        ∑ r ∈ Finset.range (j / 2 + 1),
          ((Nat.choose j (2 * r) * Nat.doubleFactorial (2 * r - 1) : ℕ) : ℝ) *
            a⁻¹ ^ r * (b / a) ^ (j - 2 * r) := by
    have hite : ∀ m ∈ Finset.range (j + 1),
        ((Nat.choose j m : ℝ) * (Real.sqrt a)⁻¹ ^ m * (b / a) ^ (j - m)) *
          (if Even m then (Nat.doubleFactorial (m - 1) : ℝ) * Real.sqrt (2 * Real.pi) else 0) =
        if Even m then
          Real.sqrt (2 * Real.pi) *
            (((Nat.choose j m * Nat.doubleFactorial (m - 1) : ℕ) : ℝ) *
              (Real.sqrt a)⁻¹ ^ m * (b / a) ^ (j - m))
        else 0 := by
      intro m _
      split_ifs <;> simp [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc]
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun m hm => m / 2) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      omega
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
      rcases hm₁.2 with ⟨r₁, rfl⟩
      rcases hm₂.2 with ⟨r₂, rfl⟩
      omega
    · intro r hr
      simp only [Finset.mem_range] at hr
      refine ⟨2 * r, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, even_two_mul r⟩
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      rcases hm.2 with ⟨r, rfl⟩
      have h2r : (r + r) / 2 = r := by omega
      have hr2 : r + r = 2 * r := by omega
      rw [h2r, hr2]
      have hsq_inv : (Real.sqrt a)⁻¹ ^ (2 * r) = a⁻¹ ^ r := by
        rw [pow_mul, inv_pow, Real.sq_sqrt ha.le]
      rw [hsq_inv]
  rw [hsum_even]
  have hsqrt : (Real.sqrt a)⁻¹ * Real.sqrt (2 * Real.pi) = Real.sqrt (2 * Real.pi / a) := by
    rw [Real.sqrt_div (by positivity), div_eq_mul_inv, mul_comm]
  calc Real.exp (b ^ 2 / (2 * a)) *
        ((Real.sqrt a)⁻¹ * (Real.sqrt (2 * Real.pi) *
          ∑ r ∈ Finset.range (j / 2 + 1),
            ((Nat.choose j (2 * r) * Nat.doubleFactorial (2 * r - 1) : ℕ) : ℝ) *
              a⁻¹ ^ r * (b / a) ^ (j - 2 * r)))
      = ((Real.sqrt a)⁻¹ * Real.sqrt (2 * Real.pi)) * Real.exp (b ^ 2 / (2 * a)) *
          ∑ r ∈ Finset.range (j / 2 + 1),
            ((Nat.choose j (2 * r) * Nat.doubleFactorial (2 * r - 1) : ℕ) : ℝ) *
              a⁻¹ ^ r * (b / a) ^ (j - 2 * r) := by ring
    _ = Real.sqrt (2 * Real.pi / a) * Real.exp (b ^ 2 / (2 * a)) *
          ∑ r ∈ Finset.range (j / 2 + 1),
            ((Nat.choose j (2 * r) * Nat.doubleFactorial (2 * r - 1) : ℕ) : ℝ) *
              a⁻¹ ^ r * (b / a) ^ (j - 2 * r) := by rw [hsqrt]

theorem OMA.solution : type_of% @OMA.S_mo_419174.main := by
  intro N a b ha
  have hvand : ∀ x : Fin N → ℝ, vandermondeProd x =
      (-1 : ℝ) ^ (N * (N - 1) / 2) *
        ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin N, x i ^ (σ i).val := by
    intro x
    rw [vandermondeProd_eq_det, ← Matrix.det_transpose, Matrix.det_apply']
    simp [Matrix.transpose_apply, Matrix.vandermonde_apply]
  have hexp : ∀ x : Fin N → ℝ,
      Real.exp (-(1 / 2 : ℝ) * (∑ k, a k * x k ^ 2) + ∑ k, b k * x k) =
        ∏ k : Fin N, Real.exp (-(1 / 2 : ℝ) * a k * x k ^ 2 + b k * x k) := by
    intro x
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hint_prod : (∫ x : Fin N → ℝ,
      Real.exp (-(1 / 2 : ℝ) * (∑ k, a k * x k ^ 2) + ∑ k, b k * x k) * vandermondeProd x) =
      (-1 : ℝ) ^ (N * (N - 1) / 2) *
        ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) *
          ∏ i : Fin N, ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * a i * t ^ 2 + b i * t) * t ^ (σ i).val := by
    simp_rw [hvand, hexp]
    have hfun : (fun x : Fin N → ℝ =>
        (∏ k : Fin N, Real.exp (-(1 / 2 : ℝ) * a k * x k ^ 2 + b k * x k)) *
          ((-1 : ℝ) ^ (N * (N - 1) / 2) *
            ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin N, x i ^ (σ i).val)) =
        fun x : Fin N → ℝ => (-1 : ℝ) ^ (N * (N - 1) / 2) *
          ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) *
            ∏ i : Fin N, Real.exp (-(1 / 2 : ℝ) * a i * x i ^ 2 + b i * x i) * x i ^ (σ i).val := by
      ext x
      rw [← mul_assoc, mul_comm (∏ k, _), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← mul_assoc, mul_comm (∏ k, _), mul_assoc, ← Finset.prod_mul_distrib]
    rw [hfun, integral_const_mul, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [integral_const_mul]
      congr 1
      exact integral_fintype_prod_volume_eq_prod
        (fun i t => Real.exp (-(1 / 2 : ℝ) * a i * t ^ 2 + b i * t) * t ^ (σ i).val)
    · intro σ _
      exact (Integrable.fintype_prod_dep fun i => integrable_gauss_monomial (ha i) (σ i).val).const_mul _
  rw [hint_prod]
  have hterm : ∀ σ : Equiv.Perm (Fin N),
      (∏ i : Fin N, ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * a i * t ^ 2 + b i * t) * t ^ (σ i).val) =
        (∏ k : Fin N, Real.sqrt (2 * Real.pi / a k) * Real.exp (b k ^ 2 / (2 * a k))) *
          ∏ i : Fin N, (gaussVandermondeMatrix a b) i (σ i) := by
    intro σ
    simp_rw [fun i => integral_gauss_monomial (ha i) (σ i).val, Finset.prod_mul_distrib]
    simp [gaussVandermondeMatrix]
  simp_rw [hterm]
  have hsum : (∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) *
      ((∏ k : Fin N, Real.sqrt (2 * Real.pi / a k) * Real.exp (b k ^ 2 / (2 * a k))) *
        ∏ i : Fin N, (gaussVandermondeMatrix a b) i (σ i))) =
      (∏ k : Fin N, Real.sqrt (2 * Real.pi / a k) * Real.exp (b k ^ 2 / (2 * a k))) *
        (gaussVandermondeMatrix a b).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    simp_rw [Matrix.transpose_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hsum, mul_assoc]
