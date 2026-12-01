import OMAStatements.S_mo_495062
import Mathlib

open MeasureTheory ProbabilityTheory Real NNReal ENNReal

private lemma doubleFactorial_le_succ (r : ℕ) : Nat.doubleFactorial r ≤ Nat.doubleFactorial (r + 1) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases r with _ | _ | r
    · simp
    · simp
    · rw [Nat.doubleFactorial_add_two, Nat.doubleFactorial_add_two]
      exact Nat.mul_le_mul (by omega) (ih r (by omega))

private lemma doubleFactorial_pred_sq_le_factorial (m : ℕ) :
    (Nat.doubleFactorial (m - 1)) ^ 2 ≤ Nat.factorial m := by
  rcases m with _ | r
  · simp
  · simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, sq]
    rw [Nat.factorial_eq_mul_doubleFactorial]
    exact Nat.mul_le_mul_right _ (doubleFactorial_le_succ r)

private lemma integrable_pow_two_mul_gaussian (k : ℕ) :
    Integrable (fun x : ℝ => x ^ (2 * k)) (gaussianReal 0 1) := by
  have hv : (1 : ℝ≥0) ≠ 0 := by norm_num
  rw [gaussianReal_of_var_ne_zero 0 hv]
  have hmeas : Measurable (gaussianPDF 0 1) := (measurable_gaussianPDFReal 0 1).ennreal_ofReal
  have hlt : ∀ᵐ x ∂volume, gaussianPDF 0 1 x < ⊤ :=
    Filter.Eventually.of_forall fun x => by rw [gaussianPDF_def]; exact ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul' hmeas hlt]
  have hbound : Integrable (fun x : ℝ => (√(2 * π))⁻¹ * (4 ^ k * (Nat.factorial k : ℝ)) * rexp (-(1 / 4) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  refine hbound.mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    exact ((measurable_gaussianPDF 0 1).ennreal_toReal).smul (measurable_id.pow_const _)
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x)]
    simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    have hpow : x ^ (2 * k) ≤ 4 ^ k * (Nat.factorial k : ℝ) * rexp (x ^ 2 / 4) := by
      have h1 := @Real.pow_div_factorial_le_exp (x ^ 2 / 4) (by positivity) k
      have h2 : (x ^ 2 / 4) ^ k = x ^ (2 * k) / 4 ^ k := by
        rw [div_pow, ← pow_mul, mul_comm 2 k]
      rw [h2, div_div, div_le_iff₀ (by positivity)] at h1
      linarith
    have hexp : rexp (-x ^ 2 / 2) * rexp (x ^ 2 / 4) = rexp (-(1 / 4) * x ^ 2) := by
      rw [← Real.exp_add]
      ring_nf
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le) ((even_two_mul k).pow_nonneg x))]
    calc
      (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) * x ^ (2 * k)
          ≤ (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) * (4 ^ k * (Nat.factorial k : ℝ) * rexp (x ^ 2 / 4)) := by
            gcongr
      _ = (√(2 * π))⁻¹ * (4 ^ k * (Nat.factorial k : ℝ)) * (rexp (-x ^ 2 / 2) * rexp (x ^ 2 / 4)) := by ring
      _ = (√(2 * π))⁻¹ * (4 ^ k * (Nat.factorial k : ℝ)) * rexp (-(1 / 4) * x ^ 2) := by rw [hexp]

private lemma integral_pow_two_mul_gaussian_le (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k) ∂(gaussianReal 0 1) ≤ 2 * 4 ^ k * (Nat.factorial k : ℝ) := by
  have hv : (1 : ℝ≥0) ≠ 0 := by norm_num
  rw [integral_gaussianReal_eq_integral_smul hv]
  have hbound : Integrable (fun x : ℝ => (√(2 * π))⁻¹ * (4 ^ k * (Nat.factorial k : ℝ)) * rexp (-(1 / 4) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  have hint_lhs : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x • x ^ (2 * k)) volume := by
    have h := integrable_pow_two_mul_gaussian k
    rw [gaussianReal_of_var_ne_zero 0 hv] at h
    have hmeas : Measurable (gaussianPDF 0 1) := (measurable_gaussianPDFReal 0 1).ennreal_ofReal
    have hlt : ∀ᵐ x ∂volume, gaussianPDF 0 1 x < ⊤ :=
      Filter.Eventually.of_forall fun x => by rw [gaussianPDF_def]; exact ENNReal.ofReal_lt_top
    rw [integrable_withDensity_iff_integrable_smul' hmeas hlt] at h
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x)]
  have hle : ∀ x : ℝ, gaussianPDFReal 0 1 x • x ^ (2 * k) ≤
      (√(2 * π))⁻¹ * (4 ^ k * (Nat.factorial k : ℝ)) * rexp (-(1 / 4) * x ^ 2) := by
    intro x
    simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    have hpow : x ^ (2 * k) ≤ 4 ^ k * (Nat.factorial k : ℝ) * rexp (x ^ 2 / 4) := by
      have h1 := @Real.pow_div_factorial_le_exp (x ^ 2 / 4) (by positivity) k
      have h2 : (x ^ 2 / 4) ^ k = x ^ (2 * k) / 4 ^ k := by
        rw [div_pow, ← pow_mul, mul_comm 2 k]
      rw [h2, div_div, div_le_iff₀ (by positivity)] at h1
      linarith
    have hexp : rexp (-x ^ 2 / 2) * rexp (x ^ 2 / 4) = rexp (-(1 / 4) * x ^ 2) := by
      rw [← Real.exp_add]
      ring_nf
    calc
      (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) * x ^ (2 * k)
          ≤ (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) * (4 ^ k * (Nat.factorial k : ℝ) * rexp (x ^ 2 / 4)) := by
            gcongr
      _ = (√(2 * π))⁻¹ * (4 ^ k * (Nat.factorial k : ℝ)) * rexp (-(1 / 4) * x ^ 2) := by
            rw [← hexp]; ring
  calc
    ∫ x : ℝ, gaussianPDFReal 0 1 x • x ^ (2 * k)
        ≤ ∫ x : ℝ, (√(2 * π))⁻¹ * (4 ^ k * (Nat.factorial k : ℝ)) * rexp (-(1 / 4) * x ^ 2) :=
          integral_mono hint_lhs hbound hle
    _ = (√(2 * π))⁻¹ * (4 ^ k * (Nat.factorial k : ℝ)) * ∫ x : ℝ, rexp (-(1 / 4) * x ^ 2) :=
          integral_const_mul _ _
    _ = (√(2 * π))⁻¹ * (4 ^ k * (Nat.factorial k : ℝ)) * √(π / (1 / 4)) := by
          rw [integral_gaussian (1 / 4)]
    _ ≤ 2 * 4 ^ k * (Nat.factorial k : ℝ) := by
          have hsqrt : (√(2 * π))⁻¹ * √(π / (1 / 4)) = √2 := by
            rw [div_div_eq_mul_div, div_one, mul_comm π 4]
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
            have h4 : √(4 : ℝ) = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
            have h2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            rw [h4]
            field_simp [hpi, h2]
            rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          have hsqrt2_le : √2 ≤ 2 := by
            rw [Real.sqrt_le_left (by norm_num)]
            norm_num
          calc
            (√(2 * π))⁻¹ * (4 ^ k * (Nat.factorial k : ℝ)) * √(π / (1 / 4))
                = ((√(2 * π))⁻¹ * √(π / (1 / 4))) * (4 ^ k * (Nat.factorial k : ℝ)) := by ring
            _ = √2 * (4 ^ k * (Nat.factorial k : ℝ)) := by rw [hsqrt]
            _ ≤ 2 * (4 ^ k * (Nat.factorial k : ℝ)) := by gcongr
            _ = 2 * 4 ^ k * (Nat.factorial k : ℝ) := by ring

private lemma coeff_hermite_sq_le (n k : ℕ) :
    (Int.cast ((Polynomial.hermite n).coeff k) : ℝ) ^ 2 ≤
      (Nat.factorial (n - k) : ℝ) * (Nat.choose n k : ℝ) ^ 2 := by
  rw [Polynomial.coeff_hermite n k]
  split_ifs with h
  · push_cast
    rw [mul_pow, mul_pow]
    have hneg : ((-1 : ℝ) ^ ((n - k) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [hneg, one_mul]
    have hnat : (Nat.doubleFactorial (n - k - 1)) ^ 2 ≤ Nat.factorial (n - k) :=
      doubleFactorial_pred_sq_le_factorial (n - k)
    have hreal : (Nat.doubleFactorial (n - k - 1) : ℝ) ^ 2 ≤ (Nat.factorial (n - k) : ℝ) := by
      exact_mod_cast hnat
    gcongr
  · simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

private lemma hermite_sq_bound (σ : ℝ) (hσ : 1 < σ) (n : ℕ) :
    Integrable (fun x : ℝ => (Polynomial.aeval (σ * x) (Polynomial.hermite n)) ^ 2) (gaussianReal 0 1) ∧
      ∫ x : ℝ, (Polynomial.aeval (σ * x) (Polynomial.hermite n)) ^ 2 ∂(gaussianReal 0 1) ≤
        2 * (n + 1 : ℝ) ^ 2 * (8 * σ ^ 2) ^ n * (Nat.factorial n : ℝ) := by
  let μ := gaussianReal 0 1
  have hsum_eq : ∀ x : ℝ, Polynomial.aeval (σ * x) (Polynomial.hermite n) =
      ∑ k ∈ Finset.range (n + 1), (Int.cast ((Polynomial.hermite n).coeff k) : ℝ) * σ ^ k * x ^ k := by
    intro x
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    have hdeg : ((Polynomial.hermite n).map (algebraMap ℤ ℝ)).natDegree < n + 1 :=
      Polynomial.natDegree_map_le.trans_lt
        (lt_of_le_of_lt Polynomial.natDegree_hermite.le (Nat.lt_succ_self n))
    rw [Polynomial.eval_eq_sum_range' hdeg]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Polynomial.coeff_map, eq_intCast, mul_pow]
    ring
  have hpw : ∀ x : ℝ, (Polynomial.aeval (σ * x) (Polynomial.hermite n)) ^ 2 ≤
      (n + 1 : ℝ) * ∑ k ∈ Finset.range (n + 1),
        ((Int.cast ((Polynomial.hermite n).coeff k) : ℝ) ^ 2 * σ ^ (2 * k) * x ^ (2 * k)) := by
    intro x
    rw [hsum_eq x]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (n + 1))
      (f := fun k => (Int.cast ((Polynomial.hermite n).coeff k) : ℝ) * σ ^ k * x ^ k)
    simp only [Finset.card_range, Nat.cast_add, Nat.cast_one] at hcs
    refine hcs.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
  have hint_rhs : Integrable (fun x : ℝ => (n + 1 : ℝ) * ∑ k ∈ Finset.range (n + 1),
      ((Int.cast ((Polynomial.hermite n).coeff k) : ℝ) ^ 2 * σ ^ (2 * k) * x ^ (2 * k))) μ := by
    refine Integrable.const_mul ?_ _
    refine integrable_finsetSum _ fun k _ => ?_
    exact (integrable_pow_two_mul_gaussian k).const_mul _
  have hint_lhs : Integrable (fun x : ℝ => (Polynomial.aeval (σ * x) (Polynomial.hermite n)) ^ 2) μ := by
    refine hint_rhs.mono' ?_ ?_
    · have hcont : Continuous (fun x : ℝ => (Polynomial.aeval (σ * x) (Polynomial.hermite n)) ^ 2) := by
        have h1 : Continuous (fun x : ℝ => σ * x) := continuous_const.mul continuous_id
        have h2 : Continuous (fun y : ℝ => Polynomial.aeval y (Polynomial.hermite n)) :=
          Polynomial.continuous_aeval _
        exact (h2.comp h1).pow 2
      exact hcont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpw x
  refine ⟨hint_lhs, ?_⟩
  have hint_le : ∫ x : ℝ, (Polynomial.aeval (σ * x) (Polynomial.hermite n)) ^ 2 ∂μ ≤
      (n + 1 : ℝ) * ∑ k ∈ Finset.range (n + 1),
        ((Int.cast ((Polynomial.hermite n).coeff k) : ℝ) ^ 2 * σ ^ (2 * k) * ∫ x : ℝ, x ^ (2 * k) ∂μ) := by
    calc
      ∫ x : ℝ, (Polynomial.aeval (σ * x) (Polynomial.hermite n)) ^ 2 ∂μ
          ≤ ∫ x : ℝ, (n + 1 : ℝ) * ∑ k ∈ Finset.range (n + 1),
              ((Int.cast ((Polynomial.hermite n).coeff k) : ℝ) ^ 2 * σ ^ (2 * k) * x ^ (2 * k)) ∂μ :=
            integral_mono hint_lhs hint_rhs hpw
      _ = (n + 1 : ℝ) * ∫ x : ℝ, ∑ k ∈ Finset.range (n + 1),
              ((Int.cast ((Polynomial.hermite n).coeff k) : ℝ) ^ 2 * σ ^ (2 * k) * x ^ (2 * k)) ∂μ :=
            integral_const_mul _ _
      _ = (n + 1 : ℝ) * ∑ k ∈ Finset.range (n + 1),
              ∫ x : ℝ, ((Int.cast ((Polynomial.hermite n).coeff k) : ℝ) ^ 2 * σ ^ (2 * k) * x ^ (2 * k)) ∂μ := by
            congr 1
            exact integral_finsetSum _ fun k _ => (integrable_pow_two_mul_gaussian k).const_mul _
      _ = (n + 1 : ℝ) * ∑ k ∈ Finset.range (n + 1),
              ((Int.cast ((Polynomial.hermite n).coeff k) : ℝ) ^ 2 * σ ^ (2 * k) * ∫ x : ℝ, x ^ (2 * k) ∂μ) := by
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            exact integral_const_mul _ _
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (Int.cast ((Polynomial.hermite n).coeff k) : ℝ) ^ 2 * σ ^ (2 * k) * ∫ x : ℝ, x ^ (2 * k) ∂μ ≤
        2 * (8 * σ ^ 2) ^ n * (Nat.factorial n : ℝ) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : (Int.cast ((Polynomial.hermite n).coeff k) : ℝ) ^ 2 ≤
        (Nat.factorial (n - k) : ℝ) * (Nat.choose n k : ℝ) ^ 2 := coeff_hermite_sq_le n k
    have h2 : ∫ x : ℝ, x ^ (2 * k) ∂μ ≤ 2 * 4 ^ k * (Nat.factorial k : ℝ) :=
      integral_pow_two_mul_gaussian_le k
    have hσ_sq : 1 ≤ σ ^ 2 := by nlinarith
    have h3 : σ ^ (2 * k) ≤ σ ^ (2 * n) := by
      rw [pow_mul, pow_mul]
      exact pow_le_pow_right₀ hσ_sq hkn
    have h4 : (4 : ℝ) ^ k ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hkn
    have hchoose_fac : (Nat.factorial (n - k) : ℝ) * (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) =
        (Nat.factorial n : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hkn
      have hreal : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) =
          (Nat.factorial n : ℝ) := by exact_mod_cast hnat
      linarith
    have hchoose_le : (Nat.choose n k : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n k
    have hint_nonneg : 0 ≤ ∫ x : ℝ, x ^ (2 * k) ∂μ :=
      integral_nonneg fun x => (even_two_mul k).pow_nonneg x
    calc
      (Int.cast ((Polynomial.hermite n).coeff k) : ℝ) ^ 2 * σ ^ (2 * k) * ∫ x : ℝ, x ^ (2 * k) ∂μ
          ≤ ((Nat.factorial (n - k) : ℝ) * (Nat.choose n k : ℝ) ^ 2) * σ ^ (2 * n) *
              (2 * 4 ^ n * (Nat.factorial k : ℝ)) := by
            refine mul_le_mul ?_ (h2.trans ?_) hint_nonneg (by positivity)
            · refine mul_le_mul h1 h3 (by positivity) (by positivity)
            · gcongr
      _ = 2 * ((Nat.choose n k : ℝ) * 4 ^ n * σ ^ (2 * n)) *
              ((Nat.factorial (n - k) : ℝ) * (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ)) := by
            ring
      _ = 2 * ((Nat.choose n k : ℝ) * 4 ^ n * σ ^ (2 * n)) * (Nat.factorial n : ℝ) := by
            rw [hchoose_fac]
      _ ≤ 2 * (2 ^ n * 4 ^ n * σ ^ (2 * n)) * (Nat.factorial n : ℝ) := by gcongr
      _ = 2 * (8 * σ ^ 2) ^ n * (Nat.factorial n : ℝ) := by
            rw [pow_mul, ← mul_pow, ← mul_pow]
            ring_nf
  calc
    ∫ x : ℝ, (Polynomial.aeval (σ * x) (Polynomial.hermite n)) ^ 2 ∂μ
        ≤ (n + 1 : ℝ) * ∑ k ∈ Finset.range (n + 1),
            ((Int.cast ((Polynomial.hermite n).coeff k) : ℝ) ^ 2 * σ ^ (2 * k) * ∫ x : ℝ, x ^ (2 * k) ∂μ) := hint_le
    _ ≤ (n + 1 : ℝ) * ∑ _k ∈ Finset.range (n + 1), (2 * (8 * σ ^ 2) ^ n * (Nat.factorial n : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => hterm k hk) (by positivity)
    _ = (n + 1 : ℝ) * ((n + 1 : ℝ) * (2 * (8 * σ ^ 2) ^ n * (Nat.factorial n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; rfl
    _ = 2 * (n + 1 : ℝ) ^ 2 * (8 * σ ^ 2) ^ n * (Nat.factorial n : ℝ) := by ring

private lemma add_one_le_two_pow (n : ℕ) : (n + 1 : ℝ) ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    push_cast
    calc
      (n : ℝ) + 1 + 1 = ((n : ℝ) + 1) + 1 := by ring
      _ ≤ 2 ^ n + 2 ^ n := by linarith
      _ = 2 ^ (n + 1) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_495062.main := by
  intro σ hσ
  have hσ_pos : 0 < σ := by linarith
  have hσ2_gt : 1 < σ ^ 2 := by nlinarith
  let q : ℝ := 1 / σ ^ 2
  have hq_pos : 0 < q := by positivity
  have hq_lt : q < 1 := by
    rw [div_lt_one (by positivity)]
    exact hσ2_gt
  let α : ℝ := 1 - q
  have hα_pos : 0 < α := by linarith
  let B : ℝ := (32 * σ ^ 2) ^ (q / α)
  have htend : Filter.Tendsto (fun n : ℕ => B ^ n / (Nat.factorial n : ℝ)) Filter.atTop (nhds 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop B
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend 1 zero_lt_one
  let K : ℝ := 2 ^ q + ∑ i ∈ Finset.range N, (2 * (32 * σ ^ 2) ^ i * (Nat.factorial i : ℝ)) ^ q / (Nat.factorial i : ℝ)
  refine ⟨K, fun n => ?_⟩
  let μ := gaussianReal 0 1
  have : IsProbabilityMeasure μ := inferInstance
  let f : ℝ → ℝ := fun x => Polynomial.aeval (σ * x) (Polynomial.hermite n)
  let A : ℝ := 2 * (n + 1 : ℝ) ^ 2 * (8 * σ ^ 2) ^ n * (Nat.factorial n : ℝ)
  have hA_pos : 0 < A := by positivity
  have hsq := hermite_sq_bound σ hσ n
  have hpw : ∀ x : ℝ, |f x| ^ (2 / σ ^ 2) ≤ A ^ q * (q * ((f x) ^ 2 / A) + α) := by
    intro x
    have hpow_eq : |f x| ^ (2 / σ ^ 2) = ((f x) ^ 2) ^ q := by
      have h2q : 2 / σ ^ 2 = 2 * q := by ring
      rw [h2q, Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs]
    rw [hpow_eq]
    have hgm := Real.geom_mean_le_arith_mean2_weighted hq_pos.le hα_pos.le
      (div_nonneg (sq_nonneg (f x)) hA_pos.le) zero_le_one (by ring : q + α = 1)
    rw [Real.one_rpow, mul_one, mul_one] at hgm
    have hmul : A ^ q * ((f x) ^ 2 / A) ^ q = ((f x) ^ 2) ^ q := by
      rw [← Real.mul_rpow hA_pos.le (div_nonneg (sq_nonneg _) hA_pos.le)]
      congr 1
      field_simp [hA_pos.ne']
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left hgm (rpow_nonneg hA_pos.le q)
  have hint_rhs : Integrable (fun x : ℝ => A ^ q * (q * ((f x) ^ 2 / A) + α)) μ := by
    refine Integrable.const_mul ?_ _
    refine Integrable.add ?_ (integrable_const α)
    exact ((hsq.1.div_const A).const_mul q)
  have hint_lhs : Integrable (fun x : ℝ => |f x| ^ (2 / σ ^ 2)) μ := by
    refine hint_rhs.mono' ?_ ?_
    · have hcont : Continuous (fun x : ℝ => |f x| ^ (2 / σ ^ 2)) := by
        have h1 : Continuous (fun x : ℝ => σ * x) := continuous_const.mul continuous_id
        have h2 : Continuous (fun y : ℝ => Polynomial.aeval y (Polynomial.hermite n)) :=
          Polynomial.continuous_aeval _
        exact ((h2.comp h1).abs).rpow_const (fun _ => Or.inr (by positivity))
      exact hcont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
      exact hpw x
  have hint_le : ∫ x : ℝ, |f x| ^ (2 / σ ^ 2) ∂μ ≤ A ^ q := by
    calc
      ∫ x : ℝ, |f x| ^ (2 / σ ^ 2) ∂μ
          ≤ ∫ x : ℝ, A ^ q * (q * ((f x) ^ 2 / A) + α) ∂μ :=
            integral_mono hint_lhs hint_rhs hpw
      _ = A ^ q * ∫ x : ℝ, (q * ((f x) ^ 2 / A) + α) ∂μ := integral_const_mul _ _
      _ = A ^ q * (∫ x : ℝ, q * ((f x) ^ 2 / A) ∂μ + ∫ _x : ℝ, α ∂μ) := by
            congr 1
            exact integral_add ((hsq.1.div_const A).const_mul q) (integrable_const α)
      _ = A ^ q * (q * ((∫ x : ℝ, (f x) ^ 2 ∂μ) / A) + α) := by
            congr 1
            rw [integral_const_mul, integral_div, integral_const, Measure.real, measure_univ,
              ENNReal.toReal_one, one_smul]
      _ ≤ A ^ q * (q * (A / A) + α) := by
            gcongr
            exact hsq.2
      _ = A ^ q := by
            rw [div_self hA_pos.ne']
            have h1 : q * 1 + α = 1 := by ring
            rw [h1, mul_one]
  have hA_le : A ≤ 2 * (32 * σ ^ 2) ^ n * (Nat.factorial n : ℝ) := by
    have hn1 : (n + 1 : ℝ) ^ 2 ≤ 4 ^ n := by
      have h := add_one_le_two_pow n
      calc
        (n + 1 : ℝ) ^ 2 ≤ (2 ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
        _ = (2 ^ 2) ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]
        _ = 4 ^ n := by norm_num
    calc
      A = 2 * (n + 1 : ℝ) ^ 2 * (8 * σ ^ 2) ^ n * (Nat.factorial n : ℝ) := rfl
      _ ≤ 2 * 4 ^ n * (8 * σ ^ 2) ^ n * (Nat.factorial n : ℝ) := by gcongr
      _ = 2 * (32 * σ ^ 2) ^ n * (Nat.factorial n : ℝ) := by
            have hpow : (4 : ℝ) ^ n * (8 * σ ^ 2) ^ n = (32 * σ ^ 2) ^ n := by
              rw [← mul_pow]
              ring_nf
            rw [mul_assoc 2 (4 ^ n), hpow]
  have hAq_le : A ^ q ≤ (2 * (32 * σ ^ 2) ^ n * (Nat.factorial n : ℝ)) ^ q :=
    Real.rpow_le_rpow hA_pos.le hA_le hq_pos.le
  refine hint_le.trans (hAq_le.trans ?_)
  by_cases hn : N ≤ n
  · have hBn : B ^ n / (Nat.factorial n : ℝ) ≤ 1 := by
      have hdist := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      exact hdist.le
    have hBn_le : B ^ n ≤ (Nat.factorial n : ℝ) :=
      (div_le_one (by positivity : (0 : ℝ) < (Nat.factorial n : ℝ))).mp hBn
    have hpow_le : ((32 * σ ^ 2) ^ n) ^ q ≤ (Nat.factorial n : ℝ) ^ α := by
      have h1 : (B ^ n) ^ α ≤ (Nat.factorial n : ℝ) ^ α :=
        Real.rpow_le_rpow (by positivity) hBn_le hα_pos.le
      have h2 : (B ^ n) ^ α = ((32 * σ ^ 2) ^ n) ^ q := by
        dsimp [B]
        rw [← Real.rpow_natCast ((32 * σ ^ 2) ^ (q / α)) n,
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast (32 * σ ^ 2) n, ← Real.rpow_mul (by positivity)]
        congr 1
        field_simp [hα_pos.ne']
      linarith
    have hfac_eq : (Nat.factorial n : ℝ) ^ α * (Nat.factorial n : ℝ) ^ q = (Nat.factorial n : ℝ) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < (Nat.factorial n : ℝ))]
      have h1 : α + q = 1 := by ring
      rw [h1, Real.rpow_one]
    calc
      (2 * (32 * σ ^ 2) ^ n * (Nat.factorial n : ℝ)) ^ q
          = 2 ^ q * ((32 * σ ^ 2) ^ n) ^ q * (Nat.factorial n : ℝ) ^ q := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ 2 ^ q * (Nat.factorial n : ℝ) ^ α * (Nat.factorial n : ℝ) ^ q := by gcongr
      _ = 2 ^ q * (Nat.factorial n : ℝ) := by rw [mul_assoc, hfac_eq]
      _ ≤ K * (Nat.factorial n : ℝ) := by
            have hK : 2 ^ q ≤ K := by
              dsimp [K]
              linarith [Finset.sum_nonneg (fun (i : ℕ) _ => by positivity : ∀ i ∈ Finset.range N, 0 ≤ (2 * (32 * σ ^ 2) ^ i * (Nat.factorial i : ℝ)) ^ q / (Nat.factorial i : ℝ))]
            gcongr
  · push Not at hn
    have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hn
    have hterm_le : (2 * (32 * σ ^ 2) ^ n * (Nat.factorial n : ℝ)) ^ q / (Nat.factorial n : ℝ) ≤ K := by
      have h1 : (2 * (32 * σ ^ 2) ^ n * (Nat.factorial n : ℝ)) ^ q / (Nat.factorial n : ℝ) ≤
          ∑ i ∈ Finset.range N, (2 * (32 * σ ^ 2) ^ i * (Nat.factorial i : ℝ)) ^ q / (Nat.factorial i : ℝ) :=
        Finset.single_le_sum
          (f := fun i => (2 * (32 * σ ^ 2) ^ i * (Nat.factorial i : ℝ)) ^ q / (Nat.factorial i : ℝ))
          (fun i _ => by positivity) hmem
      dsimp [K]
      linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) q]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial n : ℝ))).mp hterm_le
