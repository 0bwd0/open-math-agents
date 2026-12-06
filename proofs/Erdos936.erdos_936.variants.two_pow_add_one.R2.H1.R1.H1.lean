import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1

/-!
This proves the first hypothesis in @witeg4's reduction.
Remove the single factor 3 from 2^p + 1. The remaining factor is 3 modulo 8.
All its prime factors have -2 as a square, and hence are 1 or 3 modulo 8.
Their product forces an odd valuation at a prime from the second class.
-/

private theorem neg_two_pow_one_iff {p q : ℕ} (hp : Odd p) :
    (-2 : ZMod q) ^ p = 1 ↔ q ∣ 2 ^ p + 1 := by
  rw [← ZMod.natCast_eq_zero_iff (2 ^ p + 1) q, Nat.cast_add, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, hp.neg_pow, neg_eq_iff_add_eq_zero]

private theorem factor_three_mod_eight (n : ℕ) (hn : n % 8 = 3)
    (hclass : ∀ q ∈ n.primeFactors, q % 8 = 1 ∨ q % 8 = 3) :
    ∃ q ∈ n.primeFactors, q % 8 = 3 ∧ Odd (n.factorization q) := by
  classical
  by_contra! hnone
  have hf : ∀ q ∈ n.primeFactors, (q : ZMod 8) ^ n.factorization q = 1 := by
    intro q hq
    have hcast : (q : ZMod 8) = ((q % 8 : ℕ) : ZMod 8) :=
      (ZMod.natCast_mod q 8).symm
    rcases hclass q hq with h | h
    · simp [hcast, h]
    · have he : Even (n.factorization q) := Nat.not_odd_iff_even.mp (hnone q hq h)
      obtain ⟨k, hk⟩ := he
      rw [hcast, h, hk, ← two_mul, pow_mul]
      change ((3 : ZMod 8) ^ 2) ^ k = 1
      rw [show (3 : ZMod 8) ^ 2 = 1 by decide, one_pow]
  have hprod : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
    simpa [Finsupp.prod] using
      (Nat.prod_factorization_pow_eq_self (n := n) (by omega))
  have h : (n : ZMod 8) = 1 := calc
    (n : ZMod 8) = ∏ q ∈ n.primeFactors, (q : ZMod 8) ^ n.factorization q := by
      simpa only [Nat.cast_prod, Nat.cast_pow] using
        congrArg (fun a : ℕ => (a : ZMod 8)) hprod.symm
    _ = 1 := Finset.prod_eq_one hf
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, hn] at hval
  exact (by decide : (3 : ℕ) ≠ (1 : ZMod 8).val) hval

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1.H1 := by
  intro p hp hp5
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hd3 : 3 ∣ 2 ^ p + 1 := (neg_two_pow_one_iff hodd).mp (by
    rw [show (-2 : ZMod 3) = 1 by decide, one_pow])
  have hnd9 : ¬ 9 ∣ 2 ^ p + 1 := by
    intro hd9
    have ho : orderOf (-2 : ZMod 9) = 3 := orderOf_eq_prime (by decide) (by decide)
    have hdiv := orderOf_dvd_of_pow_eq_one ((neg_two_pow_one_iff hodd).mpr hd9)
    rw [ho] at hdiv
    rcases hp.eq_one_or_self_of_dvd 3 hdiv with h | h <;> omega
  obtain ⟨n, hn⟩ := hd3
  have hn0 : n ≠ 0 := by omega
  have hnot3 : ¬ 3 ∣ n := by
    rintro ⟨k, hk⟩
    exact hnd9 ⟨k, by rw [hn, hk]; omega⟩
  have hn8 : n % 8 = 3 := by
    have h8 : 8 ∣ 2 ^ p := by
      obtain ⟨k, hk⟩ : ∃ k : ℕ, p = 3 + k := ⟨p - 3, by omega⟩
      rw [hk, pow_add]
      exact ⟨2 ^ k, rfl⟩
    have hm : (3 * n) % 8 = 1 := by
      rw [← hn, Nat.add_mod, Nat.mod_eq_zero_of_dvd h8]
    rw [Nat.mul_mod] at hm
    omega
  have prime_data (q : ℕ) (hq : q.Prime) (hqn : q ∣ n) :
      (q % 8 = 1 ∨ q % 8 = 3) ∧ p ∣ q - 1 := by
    let : Fact q.Prime := ⟨hq⟩
    have hq3 : q ≠ 3 := by rintro rfl; exact hnot3 hqn
    have hqd : q ∣ 2 ^ p + 1 := hn ▸ dvd_mul_of_dvd_right hqn 3
    have hpow := (neg_two_pow_one_iff hodd).mpr hqd
    have h0 : (-2 : ZMod q) ≠ 0 := by
      intro h
      rw [h, zero_pow hp.ne_zero] at hpow
      exact zero_ne_one hpow
    have hq2 : q ≠ 2 := by
      intro h
      have hz : ((2 : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff 2 q).mpr (by rw [h])
      exact h0 (neg_eq_zero.mpr (by simpa only [Nat.cast_ofNat] using hz))
    have h1 : (-2 : ZMod q) ≠ 1 := by
      intro h
      have hz : ((3 : ℕ) : ZMod q) = 0 := calc
        ((3 : ℕ) : ZMod q) = 2 + (-2 : ZMod q) := by rw [h]; norm_num
        _ = 0 := by ring
      rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd q
          ((ZMod.natCast_eq_zero_iff 3 q).mp hz) with hq1 | hq3'
      · exact hq.ne_one hq1
      · exact hq3 hq3'
    have hs : IsSquare (-2 : ZMod q) := by
      refine ⟨(-2 : ZMod q) ^ ((p + 1) / 2), ?_⟩
      obtain ⟨k, hk⟩ := hodd
      rw [← pow_add, show (p + 1) / 2 + (p + 1) / 2 = p + 1 by omega,
        pow_succ, hpow, one_mul]
    refine ⟨(ZMod.exists_sq_eq_neg_two_iff hq2).mp hs, ?_⟩
    rw [← orderOf_eq_prime hpow h1]
    exact ZMod.orderOf_dvd_card_sub_one h0
  obtain ⟨q, hq, hq8, hv⟩ := factor_three_mod_eight n hn8 fun q hq =>
    (prime_data q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)).1
  obtain ⟨hqp, hqn, _⟩ := Nat.mem_primeFactors.mp hq
  let : Fact q.Prime := ⟨hqp⟩
  have hpd := (prime_data q hqp hqn).2
  have hq3 : q ≠ 3 := by rintro rfl; exact hnot3 hqn
  have hval : padicValNat q 3 = 0 :=
    padicValNat.eq_zero_of_not_dvd fun hd =>
      ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd q hd).elim hqp.ne_one hq3
  refine ⟨q, hqp, hq8, ?_, hpd, ?_, ?_⟩
  · have := Nat.le_of_dvd (show 0 < q - 1 from by have := hqp.two_le; omega) hpd
    omega
  · rw [hn]
    exact dvd_mul_of_dvd_right hqn 3
  · rw [hn, padicValNat.mul (by decide : (3 : ℕ) ≠ 0) hn0, hval, zero_add,
      ← Nat.factorization_def n hqp]
    exact hv
