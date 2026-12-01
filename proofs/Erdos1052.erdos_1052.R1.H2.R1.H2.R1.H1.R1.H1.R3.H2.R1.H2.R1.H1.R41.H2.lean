import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1_H1_R41

/-! The smallest odd prime factor of a unitary perfect number is a Mersenne prime
when its exponent is one. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hprod : p + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
    simpa only [hfac, pow_one, Nat.add_comm 1 p] using
      Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) ?_⟩
  intro r hr hrd
  by_contra hr2
  have hnd : ¬ r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
  have hrn : r ∣ n := (hr.dvd_mul.mp (dvd_trans hrd hprod)).resolve_left hnd
  have hle := hmin r (hr.mem_primeFactors hrn (Nat.mem_primeFactors.mp hp).2.2) hr2
  have hprime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hp2
  have heven : p + 1 = 2 * (k + 1) := by omega
  rw [heven] at hrd
  have hhalf := Nat.le_of_dvd (Nat.succ_pos k) ((hr.dvd_mul.mp hrd).resolve_left hnd)
  have := hprime.two_le
  omega
