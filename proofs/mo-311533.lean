import OMAStatements.S_mo_311533
import Mathlib

open Finset OMA.S_mo_311533

private lemma rise (n a b : ℕ) (hab : a ≤ b) (hb : b ≤ n/2) : n.choose a ≤ n.choose b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b h ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma oddSum (m : ℕ) : (∑ k ∈ range (m+2), if k % 2 = 1 then (m+1).choose k else 0) = 2^m := by
  rw [sum_range_succ']
  simp only [Nat.zero_mod, Nat.zero_ne_one, if_false, add_zero, Nat.choose_succ_succ]
  let f (k : ℕ) := if k % 2 = 1 then m.choose k else 0
  have e (k : ℕ) : (if (k+1)%2 = 1 then m.choose k + m.choose (k+1) else 0) = (if k%2 = 0 then m.choose k else 0) + f (k+1) := by
    dsimp [f]
    split_ifs <;> omega
  simp_rw [e]
  rw [sum_add_distrib]
  have hh : (∑ k ∈ range (m+1), f (k+1)) = ∑ k ∈ range (m+1), f k := by
    have h := sum_range_succ' f (m+1)
    rw [sum_range_succ] at h
    simpa [f, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)] using h.symm
  rw [hh, ← sum_add_distrib, ← Nat.sum_range_choose]
  apply sum_congr rfl
  intro k hk
  dsimp [f]
  split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_311533.main := by
  intro n hn
  constructor
  · obtain ⟨p,hp,hl,hr⟩ := Nat.exists_prime_lt_and_le_two_mul (n/3) (by omega)
    have hpn : p ≤ n := by omega
    have h : n.choose (n/3) ≤ n.choose p := by
      by_cases hhalf : p ≤ n/2
      · exact rise n _ _ (by omega) hhalf
      · rw [← Nat.choose_symm hpn]
        exact rise n _ _ (by omega) (by omega)
    exact h.trans (single_le_sum (f := n.choose) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩))
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    unfold primeSum
    rw [sum_filter, Nat.succ_sub_one, ← oddSum]
    calc
      _ ≤ ∑ k ∈ range (m+2), ((if k%2 = 1 then (m+1).choose k else 0) + (if k=2 then (m+1).choose 2 else 0)) := by
        apply sum_le_sum
        intro k hk
        by_cases h : k.Prime
        · rcases h.eq_two_or_odd with rfl | ho <;> simp [h, *]
        · simp [h]
      _ = _ := by rw [sum_add_distrib]; simp [show 2 < m+2 by omega]
