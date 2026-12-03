import OMAStatements.S_mo_484571
import Mathlib

namespace OMA.S_mo_484571

private lemma pow_mod_periodic {m per n : ℕ} (hper : n ^ (2 * per + 2) % m = n ^ 2 % m) :
    ∀ k : ℕ, 1 ≤ k → n ^ (2 * (k + per)) % m = n ^ (2 * k) % m := by
  intro k hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  have heq : 2 * (1 + r + per) = (2 * per + 2) + 2 * r := by ring
  have heq2 : 2 * (1 + r) = 2 + 2 * r := by ring
  rw [heq, heq2, pow_add, pow_add, Nat.mul_mod, hper, ← Nat.mul_mod]

private lemma pow_mod_reduce {m per n : ℕ} (hper_pos : 0 < per)
    (hper : n ^ (2 * per + 2) % m = n ^ 2 % m) :
    ∀ p : ℕ, 1 ≤ p → n ^ (2 * p) % m = n ^ (2 * ((p - 1) % per + 1)) % m := by
  intro p hp
  have hdiv : p = (p - 1) % per + 1 + per * ((p - 1) / per) := by
    have := Nat.mod_add_div (p - 1) per
    omega
  generalize hq : (p - 1) / per = q at hdiv
  rw [hdiv]
  induction q with
  | zero => simp
  | succ q ih =>
    have hrew : (p - 1) % per + 1 + per * (q + 1) =
        ((p - 1) % per + 1 + per * q) + per := by ring
    rw [hrew, pow_mod_periodic hper _ (by omega)]
    exact ih

private lemma sum_mod_reduce {m per : ℕ} (hper_pos : 0 < per)
    (hall : ∀ n ∈ Finset.Icc 1 24, n ^ (2 * per + 2) % m = n ^ 2 % m)
    {p : ℕ} (hp : 1 ≤ p) :
    (∑ n ∈ Finset.Icc 1 24, n ^ (2 * p)) % m =
      (∑ n ∈ Finset.Icc 1 24, n ^ (2 * ((p - 1) % per + 1))) % m := by
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
  congr 1
  refine Finset.sum_congr rfl (fun n hn => ?_)
  exact pow_mod_reduce hper_pos (hall n hn) p hp

private lemma mod4_per : ∀ n ∈ Finset.Icc 1 24, n ^ (2 * 1 + 2) % 4 = n ^ 2 % 4 := by decide
private lemma mod25_per : ∀ n ∈ Finset.Icc 1 24, n ^ (2 * 10 + 2) % 25 = n ^ 2 % 25 := by decide
private lemma mod49_per : ∀ n ∈ Finset.Icc 1 24, n ^ (2 * 42 + 2) % 49 = n ^ 2 % 49 := by decide

private lemma mod4_base : (∑ n ∈ Finset.Icc 1 24, n ^ (2 * 1)) % 4 = 0 := by decide

private lemma mod25_base :
    ∀ k ∈ Finset.Icc 1 10, k % 2 = 1 → (∑ n ∈ Finset.Icc 1 24, n ^ (2 * k)) % 25 = 0 := by
  decide

private lemma mod49_base :
    ∀ k ∈ Finset.Icc 1 42, k % 2 = 1 → k % 3 ≠ 0 →
      (∑ n ∈ Finset.Icc 1 24, n ^ (2 * k)) % 49 = 0 := by
  decide

private theorem w_main :
    70 ^ 2 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * 1) ∧
      ∀ p : ℕ, p.Prime → 3 < p → 70 ^ 2 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) := by
  refine ⟨by decide, fun p hp hp3 => ?_⟩
  have hp1 : 1 ≤ p := by omega
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hp_not3 : p % 3 ≠ 0 := by
    intro h3
    have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h3
    rcases (Nat.dvd_prime hp).1 hdvd with h1 | h1 <;> omega
  have h4 : 4 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) := by
    rw [Nat.dvd_iff_mod_eq_zero, sum_mod_reduce (by decide : 0 < 1) mod4_per hp1]
    simpa using mod4_base
  have h25 : 25 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) := by
    rw [Nat.dvd_iff_mod_eq_zero, sum_mod_reduce (by decide : 0 < 10) mod25_per hp1]
    apply mod25_base ((p - 1) % 10 + 1)
    · rw [Finset.mem_Icc]; omega
    · omega
  have h49 : 49 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) := by
    rw [Nat.dvd_iff_mod_eq_zero, sum_mod_reduce (by decide : 0 < 42) mod49_per hp1]
    apply mod49_base ((p - 1) % 42 + 1)
    · rw [Finset.mem_Icc]; omega
    · omega
    · omega
  have h100 : 4 * 25 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h4 h25
  have h4900 : (4 * 25) * 49 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h100 h49
  simpa using h4900

end OMA.S_mo_484571

theorem OMA.solution : type_of% @OMA.S_mo_484571.main := OMA.S_mo_484571.w_main
