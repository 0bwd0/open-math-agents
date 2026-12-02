import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1
import Mathlib

/-!
Step AgrawalConjecture.agrawal_conjecture.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction
AgrawalConjecture.agrawal_conjecture.R1.H1.R1.H2.R1.

The glue of this reduction: the residue form of the statement implies the original one. Given an odd
composite `n > 1` and a prime `p ≥ 5` coprime to `n` with `(p + 2) · minFac n ≤ n` and `p ∤ n² - 1`:
* `minFac n ≥ 3`, since `n` is odd, so `n ≥ 7 · 3 = 21`;
* `p mod 6` is `1` or `5`, since `p` is a prime other than `2` and `3`;
* `n mod p` is not `0` (coprime), not `1` (else `p ∣ n - 1`) and not `p - 1` (else `p ∣ n + 1`),
  and `n² - 1 = (n - 1)(n + 1)`; so `2 ≤ n mod p ≤ p - 2`.
The hypothesis then gives a prime power `q^k ∣ n` with the required non-divisibility.
-/

namespace OMA.AgrawalR1H1R1H2R1H1Proof

theorem sq_sub_one (n : ℕ) (hn : 1 ≤ n) : n ^ 2 - 1 = (n - 1) * (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h : (m + 1) ^ 2 = m * (m + 1 + 1) + 1 := by ring
  rw [h, Nat.add_sub_cancel]

theorem mod_six (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 2 h with h' | h' <;> omega
  have h3 : ¬ 3 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 h with h' | h' <;> omega
  omega

end OMA.AgrawalR1H1R1H2R1H1Proof

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro h n p hn hnp hodd hp hp5 hcop hmin hsq
  -- the smallest prime factor of `n` is at least `3`
  have hmf : 3 ≤ n.minFac := by
    have hpr : n.minFac.Prime := Nat.minFac_prime (by omega)
    have h2 : n.minFac ≠ 2 := by
      intro h2
      have hd : 2 ∣ n := h2 ▸ Nat.minFac_dvd n
      obtain ⟨t, ht⟩ := hodd
      omega
    have := hpr.two_le
    omega
  have h21 : 21 ≤ n := by nlinarith
  -- `n mod p` avoids `0`, `1` and `p - 1`
  have hp2 := hp.two_le
  have hlt : n % p < p := Nat.mod_lt n (by omega)
  have h0 : n % p ≠ 0 := by
    intro h0
    have hd : p ∣ n := Nat.dvd_of_mod_eq_zero h0
    have : p ∣ Nat.gcd n p := Nat.dvd_gcd hd dvd_rfl
    rw [hcop] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have h1 : n % p ≠ 1 := by
    intro h1
    apply hsq
    have hd : p ∣ n - 1 := by
      have hm : 1 ≡ n [MOD p] := by
        unfold Nat.ModEq; rw [h1, Nat.mod_eq_of_lt (by omega)]
      exact (Nat.modEq_iff_dvd' (by omega)).mp hm
    rw [OMA.AgrawalR1H1R1H2R1H1Proof.sq_sub_one n (by omega)]
    exact Dvd.dvd.mul_right hd _
  have hpm : n % p ≠ p - 1 := by
    intro hpm
    apply hsq
    have hd : p ∣ n + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hpm, Nat.mod_eq_of_lt (show 1 < p by omega)]
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    rw [OMA.AgrawalR1H1R1H2R1H1Proof.sq_sub_one n (by omega)]
    exact Dvd.dvd.mul_left hd _
  obtain ⟨q, k, hq, hk, hqk, hnd⟩ := h n p h21 hnp hodd hmf hp
    (OMA.AgrawalR1H1R1H2R1H1Proof.mod_six p hp hp5) (by omega) (by omega) hmin
  exact ⟨q ^ k, ⟨q, k, hq.prime, by omega, rfl⟩, hqk, hnd⟩
