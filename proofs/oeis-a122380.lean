import OMAStatements.S_oeis_a122380
import Mathlib

open Filter Topology Finset OMA.S_oeis_a122380

private lemma fac_bound (m : ℕ) : 256 ^ m ≤ (m + 256).factorial := by
  induction m with
  | zero => exact Nat.factorial_pos _
  | succ m ih =>
    rw [pow_succ, Nat.succ_add, Nat.factorial_succ, Nat.mul_comm (256 ^ m)]
    exact Nat.mul_le_mul (by omega) ih

private def bad (N : ℕ) := (Icc 1 N).filter (fun k => ¬k ^ 2 < (P k).factorial)

private lemma bad_count (N : ℕ) : (bad N).card ≤ 2 ^ (Nat.log 16 N + 257) * 4 ^ (Nat.log 16 N + 1) := by
  let m := Nat.log 16 N
  have hu : N < 16 ^ (m+1) := Nat.lt_pow_succ_log_self (by decide) N
  have hs : bad N ⊆ Nat.smoothNumbersUpTo N (m+257) := by
    intro k hk
    obtain ⟨hk, hf⟩ := mem_filter.mp hk
    obtain ⟨hk₀, hkN⟩ := mem_Icc.mp hk
    apply Nat.mem_smoothNumbersUpTo.mpr
    refine ⟨hkN, Nat.mem_smoothNumbers.mpr ⟨by omega, ?_⟩⟩
    intro p hp
    have hp' : p ≤ P k := Finset.le_sup (f := id) (List.mem_toFinset.mpr hp)
    by_contra! hh
    apply hf
    calc
      k ^ 2 < (16 ^ (m+1)) ^ 2 := by gcongr; omega
      _ = 256 ^ (m+1) := by rw [← pow_mul, Nat.mul_comm (m+1), pow_mul]; rfl
      _ ≤ (m+1+256).factorial := fac_bound _
      _ ≤ (P k).factorial := Nat.factorial_le (by omega)
  have hpc : (m+257).primesBelow.card ≤ m+257 := by
    simpa [Nat.primesBelow] using (card_filter_le (range (m+257)) Nat.Prime)
  have hsq : N.sqrt ≤ 4^(m+1) := by
    have he : (16 : ℕ) ^ (m+1) = (4^(m+1))^2 := by rw [← pow_mul, Nat.mul_comm (m+1), pow_mul]; rfl
    simpa [he, Nat.sqrt_eq'] using Nat.sqrt_le_sqrt hu.le
  exact (card_le_card hs).trans ((Nat.smoothNumbersUpTo_card_le _ _).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hpc) hsq))

theorem OMA.solution : type_of% @OMA.S_oeis_a122380.main := by
  have hl : Tendsto (Nat.log 16) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (16^b)] with n hn
    exact Nat.le_log_of_pow_le (by decide) hn
  have hz : Tendsto (fun N : ℕ => ((bad N).card : ℝ) / N) atTop (𝓝 0) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).comp hl
    have hlim := hp.const_mul ((2:ℝ)^257 * 4)
    rw [mul_zero] at hlim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Eventually.of_forall (fun n => by positivity)
    filter_upwards [eventually_ge_atTop 1] with N hN
    let m := Nat.log 16 N
    have hc : ((bad N).card : ℝ) ≤ 2 ^ (m+257) * 4 ^ (m+1) := by exact_mod_cast bad_count N
    have hd : (16:ℝ)^m ≤ N := by exact_mod_cast Nat.pow_log_le_self 16 (by omega : N ≠ 0)
    change _ ≤ ((2:ℝ)^257 * 4) * (1/2)^m
    apply (div_le_iff₀ (by exact_mod_cast hN : (0:ℝ) < N)).2
    calc
      _ ≤ _ := hc
      _ = ((2:ℝ)^257 * 4) * (1/2)^m * 16^m := by rw [pow_add, pow_succ]; rw [mul_assoc _ ((1/2:ℝ)^m), ← mul_pow]; norm_num; rw [show (8:ℝ) = 2 * 4 by norm_num, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub hz
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have he := card_filter_add_card_filter_not (s := Icc 1 N) (fun k => k ^ 2 < (P k).factorial)
  rw [Nat.card_Icc] at he
  change _ + (bad N).card = _ at he
  simp at he
  have he' := congrArg (fun n : ℕ => (n : ℝ)) he
  push_cast at he'
  change 1 - _ / _ = _ / _
  field_simp [show (N:ℝ) ≠ 0 by exact_mod_cast (by omega : N ≠ 0)]
  linarith
