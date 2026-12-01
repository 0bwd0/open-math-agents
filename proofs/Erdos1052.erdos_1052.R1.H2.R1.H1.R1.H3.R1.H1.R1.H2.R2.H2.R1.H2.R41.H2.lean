import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H2_R41

/-! If the least odd prime factor of a unitary perfect number occurs exactly once,
its successor is a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H2_R41.H2 := by
  intro n p hn hp hp₂ hmin hexp
  have hfac : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hp
  rw [hexp, pow_one, Nat.add_comm] at hfac
  refine ⟨(p + 1).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro r hr hdiv
  by_contra hr₂
  have hnd : ¬ r ∣ 2 := fun h => hr₂ ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
  have hrn := (hr.dvd_mul.mp (hdiv.trans hfac)).resolve_left hnd
  have hle := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩) hr₂
  have hprime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hp₂
  have heq : p + 1 = 2 * (k + 1) := by omega
  rw [heq] at hdiv
  have hhalf := Nat.le_of_dvd (Nat.succ_pos k) ((hr.dvd_mul.mp hdiv).resolve_left hnd)
  have := hprime.two_le
  omega
