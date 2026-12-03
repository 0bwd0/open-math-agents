import OMAStatements.S_mo_361276
import Mathlib

namespace OMA.S_mo_361276

theorem solution_aux : type_of% @OMA.S_mo_361276.main := by
  intro n hn
  let φ : ℝ → ℝ := fun t => t ^ (n + 1) - t ^ n - 1
  have hφ_cont : ContinuousOn φ (Set.Icc 1 2) :=
    ((continuous_pow (n + 1)).sub (continuous_pow n) |>.sub continuous_const).continuousOn
  have hφ1 : φ 1 = -1 := by simp [φ]
  have hφ2 : 0 ≤ φ 2 := by
    dsimp only [φ]
    have hpow : (2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ n = (2 : ℝ) ^ n := by
      rw [pow_succ]; ring
    have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      simpa using this
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (φ 1) (φ 2) := ⟨by linarith [hφ1], hφ2⟩
  obtain ⟨b, hbIcc, hφb⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hφ_cont h0_mem
  have hb1 : 1 ≤ b := hbIcc.1
  have hbpos : 0 < b := by linarith
  have hbne : b ≠ 0 := ne_of_gt hbpos
  have hbeq : b ^ (n + 1) - b ^ n - 1 = 0 := hφb
  have hbsub : b - 1 = (1 / b) ^ n := by
    have h1 : b ^ n * (b - 1) = 1 := by
      have : b ^ (n + 1) = b ^ n * b := pow_succ b n
      linarith
    rw [one_div, inv_pow]
    exact eq_inv_of_mul_eq_one_right (by linarith)
  let S : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, (1 / b) ^ (j + 1)
  have hS_nonneg : ∀ k, 0 ≤ S k := fun k =>
    Finset.sum_nonneg fun j _ => by positivity
  have hS_succ : ∀ k, S (k + 1) = (S k + 1) / b := fun k => by
    dsimp only [S]
    rw [Finset.sum_range_succ']
    have hsum : (∑ j ∈ Finset.range k, (1 / b) ^ (j + 1 + 1)) =
        (1 / b) * ∑ j ∈ Finset.range k, (1 / b) ^ (j + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']
    rw [hsum]
    ring
  have h1Sn : 0 < 1 + S n := by linarith [hS_nonneg n]
  let a : ℝ := b ^ (-(1 + S n)⁻¹)
  have hapos : 0 < a := Real.rpow_pos_of_pos hbpos _
  have hane : a ≠ 0 := ne_of_gt hapos
  have hiter : ∀ k : ℕ, ∀ x : ℝ, 0 < x →
      ((fun y : ℝ => (y / a) ^ (1 / b))^[k] x) = a ^ (-S k) * x ^ ((1 / b) ^ k) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp [S, Real.rpow_one]
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply', ih x hx]
      have hdiv : a ^ (-S k) * x ^ ((1 / b) ^ k) / a =
          a ^ (-S k - 1) * x ^ ((1 / b) ^ k) := by
        rw [div_eq_mul_inv, mul_comm (a ^ (-S k)), mul_assoc, mul_comm (x ^ _), ← mul_assoc]
        congr 1
        rw [← Real.rpow_neg_one a, ← Real.rpow_add hapos]
        congr 1; ring
      rw [hdiv, Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos hapos _))
        (le_of_lt (Real.rpow_pos_of_pos hx _)),
        ← Real.rpow_mul (le_of_lt hapos), ← Real.rpow_mul (le_of_lt hx)]
      congr 1
      · congr 1
        rw [hS_succ k]; ring
      · congr 1
        rw [pow_succ]
  have hab_eq : a * b = a ^ (-S n) := by
    dsimp only [a]
    conv_lhs =>
      rw [← Real.rpow_one b]
    rw [← Real.rpow_add hbpos, ← Real.rpow_mul (le_of_lt hbpos)]
    congr 1
    have h1ne : 1 + S n ≠ 0 := ne_of_gt h1Sn
    field_simp [h1ne]
    ring
  refine ⟨a, b, hapos, hbpos, hbeq, ?_, ?_, ?_⟩
  · intro x hx
    rw [mul_div_cancel_left₀ _ hane, ← Real.rpow_mul (le_of_lt hx),
      mul_one_div_cancel hbne, Real.rpow_one]
  · intro y hy
    rw [← Real.rpow_mul (le_of_lt (div_pos hy hapos)),
      one_div_mul_cancel hbne, Real.rpow_one, mul_div_cancel₀ _ hane]
  · intro x hx
    have hd : HasDerivAt (fun t : ℝ => a * t ^ b) (a * (b * x ^ (b - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).const_mul a
    have hval : a * (b * x ^ (b - 1)) = ((fun y : ℝ => (y / a) ^ (1 / b))^[n] x) := by
      rw [hiter n x hx, ← mul_assoc, hab_eq, hbsub]
    rwa [hval] at hd

end OMA.S_mo_361276

theorem OMA.solution : type_of% @OMA.S_mo_361276.main := OMA.S_mo_361276.solution_aux
