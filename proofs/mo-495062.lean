import OMAStatements.S_mo_495062
import Mathlib

namespace OMA.P495

open Polynomial

theorem herm_deriv (n : ℕ) :
    derivative (hermite (n + 1)) = ((n : ℤ) + 1) • hermite n := by
  induction n with
  | zero => simp [hermite_zero]
  | succ n ih =>
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, ih,
      derivative_smul]
    rw [hermite_succ n]
    simp only [zsmul_eq_mul]
    push_cast
    ring

theorem herm_rec (n : ℕ) :
    hermite (n + 2) = X * hermite (n + 1) - ((n : ℤ) + 1) • hermite n := by
  rw [hermite_succ (n + 1), herm_deriv]

theorem herm_bound : ∀ n : ℕ, ∀ y : ℝ,
    |aeval y (hermite n)| ≤ (|y| + Real.sqrt n) ^ n
  | 0, y => by simp
  | 1, y => by
      simp
  | n + 2, y => by
      have h1 := herm_bound (n + 1) y
      have h0 := herm_bound n y
      rw [herm_rec]
      simp only [map_sub, map_mul, aeval_X, zsmul_eq_mul, map_intCast]
      push_cast
      have ha : 0 ≤ |y| := abs_nonneg y
      have s0 : Real.sqrt n ≤ Real.sqrt (n + 1 : ℕ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      have s1 : Real.sqrt (n + 1 : ℕ) ≤ Real.sqrt (n + 2 : ℕ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      have sq1 : Real.sqrt (n + 1 : ℕ) ^ 2 = (n : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have sq2 : Real.sqrt (n + 2 : ℕ) ^ 2 = (n : ℝ) + 2 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
      have hs1 : 0 ≤ Real.sqrt (n + 1 : ℕ) := Real.sqrt_nonneg _
      set T := |y| + Real.sqrt (n + 1 : ℕ) with hT
      have hT0 : 0 ≤ T := by positivity
      have h0' : |aeval y (hermite n)| ≤ T ^ n :=
        h0.trans (pow_le_pow_left₀ (by positivity) (by linarith) n)
      have key : |y| * T + ((n : ℝ) + 1) ≤ (|y| + Real.sqrt (n + 2 : ℕ)) ^ 2 := by
        nlinarith
      have hTn : 0 ≤ T ^ n := pow_nonneg hT0 n
      calc _
          ≤ |y| * |aeval y (hermite (n + 1))| + ((n : ℝ) + 1) * |aeval y (hermite n)| := by
            refine (abs_sub _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul]
            congr 2
            exact abs_of_nonneg (by positivity)
        _ ≤ |y| * T ^ (n + 1) + ((n : ℝ) + 1) * T ^ n := by
            gcongr
        _ = T ^ n * (|y| * T + ((n : ℝ) + 1)) := by ring
        _ ≤ (|y| + Real.sqrt (n + 2 : ℕ)) ^ n * (|y| + Real.sqrt (n + 2 : ℕ)) ^ 2 := by
            gcongr
            linarith
        _ = _ := by push_cast; ring

theorem pow_le_exp (y : ℝ) (n : ℕ) :
    (y + Real.sqrt n) ^ (2 * n) ≤ 2 * 16 ^ n * (n.factorial : ℝ) * Real.exp (y ^ 2 / 4) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have e1 : (y + Real.sqrt n) ^ 2 ≤ 2 * y ^ 2 + 2 * n := by
    nlinarith [sq_nonneg (y - Real.sqrt n)]
  have step1 : (y + Real.sqrt n) ^ (2 * n) ≤ (2 * y ^ 2 + 2 * n) ^ n := by
    rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) e1 n
  have hA : (2 * y ^ 2) ^ n ≤ 8 ^ n * n.factorial * Real.exp (y ^ 2 / 4) := by
    have := Real.pow_div_factorial_le_exp (x := y ^ 2 / 4) (by positivity) n
    rw [div_le_iff₀ hf] at this
    calc (2 * y ^ 2) ^ n = 8 ^ n * (y ^ 2 / 4) ^ n := by
          rw [← mul_pow]; ring_nf
      _ ≤ 8 ^ n * (Real.exp (y ^ 2 / 4) * n.factorial) := by gcongr
      _ = _ := by ring
  have hB : (2 * (n : ℝ)) ^ n ≤ 8 ^ n * n.factorial * Real.exp (y ^ 2 / 4) := by
    have := Real.pow_div_factorial_le_exp (x := (n : ℝ)) hn n
    rw [div_le_iff₀ hf, ← Real.exp_one_pow] at this
    have he : Real.exp 1 ≤ 4 := by
      have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
    have hx : 1 ≤ Real.exp (y ^ 2 / 4) := Real.one_le_exp (by positivity)
    calc (2 * (n : ℝ)) ^ n = 2 ^ n * (n : ℝ) ^ n := mul_pow _ _ _
      _ ≤ 2 ^ n * (Real.exp 1 ^ n * n.factorial) := by gcongr
      _ ≤ 2 ^ n * (4 ^ n * n.factorial) := by gcongr
      _ = 8 ^ n * n.factorial * 1 := by rw [show (8 : ℝ) = 2 * 4 by norm_num, mul_pow]; ring
      _ ≤ _ := by gcongr
  have hmax : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ n ≤ 2 ^ n * (a ^ n + b ^ n) := by
    intro a b ha hb
    rcases le_total a b with h | h
    · calc (a + b) ^ n ≤ (2 * b) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
        _ = 2 ^ n * b ^ n := mul_pow _ _ _
        _ ≤ _ := by gcongr; linarith [pow_nonneg ha n]
    · calc (a + b) ^ n ≤ (2 * a) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
        _ = 2 ^ n * a ^ n := mul_pow _ _ _
        _ ≤ _ := by gcongr; linarith [pow_nonneg hb n]
  calc (y + Real.sqrt n) ^ (2 * n) ≤ (2 * y ^ 2 + 2 * n) ^ n := step1
    _ ≤ 2 ^ n * ((2 * y ^ 2) ^ n + (2 * (n : ℝ)) ^ n) := hmax _ _ (by positivity) (by positivity)
    _ ≤ 2 ^ n * (8 ^ n * n.factorial * Real.exp (y ^ 2 / 4) +
          8 ^ n * n.factorial * Real.exp (y ^ 2 / 4)) := by gcongr
    _ = _ := by rw [show (16 : ℝ) = 2 * 8 by norm_num, mul_pow]; ring

theorem integrable_exp_sq :
    MeasureTheory.Integrable (fun x : ℝ => Real.exp (x ^ 2 / 4))
      (ProbabilityTheory.gaussianReal 0 1) := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero _ one_ne_zero,
    MeasureTheory.integrable_withDensity_iff_integrable_smul'
      (ProbabilityTheory.measurable_gaussianPDF _ _)
      (Filter.Eventually.of_forall fun _ => ProbabilityTheory.gaussianPDF_lt_top)]
  have h := (integrable_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by norm_num)).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [ProbabilityTheory.toReal_gaussianPDF, ProbabilityTheory.gaussianPDFReal,
    smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem factorial_bound (q : ℝ) (hq1 : q < 1) :
    ∃ C : ℝ, ∀ n : ℕ, ((16 : ℝ) ^ q) ^ n * (n.factorial : ℝ) ^ q ≤ C * n.factorial := by
  set A : ℝ := ((16 : ℝ) ^ q) ^ (1 - q)⁻¹ with hA
  have hpos : 0 < 1 - q := by linarith
  refine ⟨Real.exp A ^ (1 - q), fun n => ?_⟩
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hA0 : 0 ≤ A := by positivity
  have h := Real.pow_div_factorial_le_exp (x := A) hA0 n
  have h2 : (A ^ n / n.factorial) ^ (1 - q) ≤ Real.exp A ^ (1 - q) :=
    Real.rpow_le_rpow (by positivity) h hpos.le
  rw [Real.div_rpow (by positivity) hf.le, div_le_iff₀ (by positivity)] at h2
  have e0 : A ^ (1 - q) = (16 : ℝ) ^ q := by
    rw [hA, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hpos.ne', Real.rpow_one]
  have e1 : (A ^ n) ^ (1 - q) = ((16 : ℝ) ^ q) ^ n := by
    rw [← e0]
    simp only [← Real.rpow_natCast]
    rw [← Real.rpow_mul hA0, ← Real.rpow_mul hA0, mul_comm]
  rw [e1] at h2
  calc ((16 : ℝ) ^ q) ^ n * (n.factorial : ℝ) ^ q
      ≤ Real.exp A ^ (1 - q) * (n.factorial : ℝ) ^ (1 - q) * (n.factorial : ℝ) ^ q := by
        gcongr
    _ = Real.exp A ^ (1 - q) * n.factorial := by
        rw [mul_assoc, ← Real.rpow_add hf, sub_add_cancel, Real.rpow_one]

end OMA.P495

open OMA.P495 in
theorem OMA.solution : type_of% @OMA.S_mo_495062.main := by
  intro σ hσ
  have hσ0 : 0 < σ := by linarith
  set q : ℝ := 1 / σ ^ 2 with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [hqdef, div_lt_one (by positivity)]; nlinarith
  have hqσ : q * σ ^ 2 = 1 := by rw [hqdef]; field_simp
  have hp : 2 / σ ^ 2 = 2 * q := by rw [hqdef]; ring
  obtain ⟨C, hC⟩ := factorial_bound q hq1
  set M : ℝ := ∫ x, Real.exp (x ^ 2 / 4) ∂(ProbabilityTheory.gaussianReal 0 1) with hM
  have hM0 : 0 ≤ M := MeasureTheory.integral_nonneg (fun x => (Real.exp_pos _).le)
  refine ⟨M * (2 ^ q * C), fun n => ?_⟩
  set c : ℝ := (2 * 16 ^ n * (n.factorial : ℝ)) ^ q with hc
  have hc0 : 0 ≤ c := by positivity
  -- pointwise bound
  have hpt : ∀ x : ℝ, |Polynomial.aeval (σ * x) (Polynomial.hermite n)| ^ (2 / σ ^ 2)
      ≤ c * Real.exp (x ^ 2 / 4) := by
    intro x
    have hb := herm_bound n (σ * x)
    set y := |σ * x| with hy
    have hy0 : 0 ≤ y := abs_nonneg _
    have hy2 : y ^ 2 = σ ^ 2 * x ^ 2 := by rw [hy, sq_abs, mul_pow]
    have h1 : |Polynomial.aeval (σ * x) (Polynomial.hermite n)| ^ (2 / σ ^ 2)
        ≤ ((y + Real.sqrt n) ^ n) ^ (2 * q) := by
      rw [hp]; exact Real.rpow_le_rpow (abs_nonneg _) hb (by positivity)
    have h2 : ((y + Real.sqrt n) ^ n) ^ (2 * q) = ((y + Real.sqrt n) ^ (2 * n)) ^ q := by
      rw [Real.rpow_mul (by positivity)]
      congr 1
      rw [Real.rpow_two, ← pow_mul, mul_comm]
    have h3 : ((y + Real.sqrt n) ^ (2 * n)) ^ q
        ≤ (2 * 16 ^ n * (n.factorial : ℝ) * Real.exp (y ^ 2 / 4)) ^ q :=
      Real.rpow_le_rpow (by positivity) (pow_le_exp y n) hq0
    have h4 : (2 * 16 ^ n * (n.factorial : ℝ) * Real.exp (y ^ 2 / 4)) ^ q
        = c * Real.exp (x ^ 2 / 4) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul, hy2]
      congr 2
      linear_combination (x ^ 2 / 4) * hqσ
    rw [h2] at h1
    linarith
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun x : ℝ => |Polynomial.aeval (σ * x) (Polynomial.hermite n)| ^ (2 / σ ^ 2))
      (ProbabilityTheory.gaussianReal 0 1) := by
    apply Continuous.aestronglyMeasurable
    refine Continuous.rpow_const ?_ (fun _ => Or.inr (by positivity))
    exact ((Polynomial.continuous_aeval _).comp (continuous_const.mul continuous_id)).abs
  have hint : MeasureTheory.Integrable
      (fun x : ℝ => |Polynomial.aeval (σ * x) (Polynomial.hermite n)| ^ (2 / σ ^ 2))
      (ProbabilityTheory.gaussianReal 0 1) := by
    refine MeasureTheory.Integrable.mono' (integrable_exp_sq.const_mul c) hmeas
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt x
  refine ⟨hint, ?_⟩
  calc ∫ x, |Polynomial.aeval (σ * x) (Polynomial.hermite n)| ^ (2 / σ ^ 2)
        ∂(ProbabilityTheory.gaussianReal 0 1)
      ≤ ∫ x, c * Real.exp (x ^ 2 / 4) ∂(ProbabilityTheory.gaussianReal 0 1) :=
        MeasureTheory.integral_mono hint (integrable_exp_sq.const_mul c) hpt
    _ = c * M := by rw [MeasureTheory.integral_const_mul]
    _ ≤ M * (2 ^ q * C) * n.factorial := by
        have hcb : c ≤ 2 ^ q * (C * n.factorial) := by
          rw [hc, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
          have : ((16 : ℝ) ^ n) ^ q = ((16 : ℝ) ^ q) ^ n := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
              Real.rpow_mul (by norm_num), Real.rpow_natCast]
          rw [this, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hC n) (by positivity)
        nlinarith
