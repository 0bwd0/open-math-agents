import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R1_H1_R41

/-! If the least odd prime factor of a unitary perfect number occurs once,
its successor is a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  have hprod := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  have hdiv : p + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3.prod_eq_two_mul_up hn]
    simpa only [hexp, pow_one, Nat.add_comm 1 p] using hprod
  refine ⟨(p + 1).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro r hr hrd
  by_contra hr2
  have hrnd : ¬ r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
  have hrn := (hr.dvd_mul.mp (hrd.trans hdiv)).resolve_left hrnd
  have hle := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩) hr2
  have hprime := (Nat.mem_primeFactors.mp hp).1
  have hodd := hprime.eq_two_or_odd.resolve_left hp2
  have hdouble : p + 1 = 2 * ((p + 1) / 2) := by omega
  have hhalf : r ∣ (p + 1) / 2 := (hr.dvd_mul.mp (hdouble ▸ hrd)).resolve_left hrnd
  have hpge := hprime.two_le
  have := Nat.le_of_dvd (by omega : 0 < (p + 1) / 2) hhalf
  omega
