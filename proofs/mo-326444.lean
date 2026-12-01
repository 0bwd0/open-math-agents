import OMAStatements.S_mo_326444
import Mathlib
open OMA.S_mo_326444 ArithmeticFunction

private lemma cm (a b : ℕ) : chi (a*b) = chi a * chi b := by
  unfold chi
  rw [Nat.mul_mod]
  have ha := Nat.mod_lt a (by decide : 0<4)
  have hb := Nat.mod_lt b (by decide : 0<4)
  interval_cases a % 4 <;> interval_cases b % 4 <;> decide

private lemma cs (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, chi n = (if N%4=1 ∨ N%4=2 then 1 else 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    unfold chi
    split_ifs <;> omega

private lemma cp (k n : ℕ) (hk : 0<k) : (if n.Coprime k then (1:ℤ) else 0) = ∑ d ∈ k.divisors, if d ∣ n then moebius d else 0 := by
  rw [← Finset.sum_filter]
  have h : k.divisors.filter (· ∣ n) = (n.gcd k).divisors := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hk.ne', (Nat.gcd_pos_of_pos_right n hk).ne', and_comm]
  rw [h, ← coe_zeta_mul_apply, coe_zeta_mul_moebius, one_apply]

private lemma multiples (N d : ℕ) (hd : 0 < d) : (∑ n ∈ Finset.Icc 1 N, if d ∣ n then chi n else 0) = chi d * ∑ m ∈ Finset.Icc 1 (N/d), chi m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.succ_div]
    by_cases h : d ∣ N+1
    · simp only [if_pos h]
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le (N/d))), mul_add]
      congr 1
      have hh := Nat.div_mul_cancel h
      rw [Nat.succ_div, if_pos h] at hh
      rw [← hh, cm, mul_comm]
    · simp [h]

theorem OMA.solution : type_of% @OMA.S_mo_326444.main := by
  intro k hk Y _
  let N := ⌊Y⌋₊
  change |∑ n ∈ Finset.Icc 1 N, _| ≤ _
  simp_rw [cp k _ hk, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ k.divisors, (1:ℤ) := by
      apply Finset.sum_le_sum
      intro d hd
      have he : ∀ n, chi n * (if d ∣ n then moebius d else 0) = moebius d * (if d ∣ n then chi n else 0) := by
        intro n; split <;> simp [*, mul_comm]
      simp_rw [he]
      rw [← Finset.mul_sum, multiples N d (Nat.pos_of_mem_divisors hd), cs, abs_mul, abs_moebius]
      unfold chi
      split_ifs <;> norm_num
    _ = _ := by simp
