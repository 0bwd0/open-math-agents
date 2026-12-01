import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H4_R41

/-! If the smallest odd prime factor of a unitary perfect number occurs once, then its
successor is a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H4_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hdiv : p + 1 ∣ 2 * n := by
    have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    rwa [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, hfac, pow_one, add_comm 1 p] at h
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) ?_⟩
  intro r hr hrd
  by_contra hr2
  have hrnd : ¬ r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
  have hrn := (hr.dvd_mul.mp (hrd.trans hdiv)).resolve_left hrnd
  have hle := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩) hr2
  have hprime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hp2
  have heq : p + 1 = 2 * (k + 1) := by omega
  rw [heq] at hrd
  have hsmall := Nat.le_of_dvd (Nat.succ_pos k) ((hr.dvd_mul.mp hrd).resolve_left hrnd)
  have := hprime.two_le
  omega
