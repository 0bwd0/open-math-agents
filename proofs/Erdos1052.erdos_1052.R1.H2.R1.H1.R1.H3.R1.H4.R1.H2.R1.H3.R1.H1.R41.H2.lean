import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R41

/-! If the smallest odd prime factor of a unitary perfect number occurs once,
then its successor is a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin he
  obtain ⟨hpp, _, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hprod := Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q ^ n.factorization q) hp
  change 1 + p ^ n.factorization p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) at hprod
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, he, pow_one, Nat.add_comm 1 p] at hprod
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) ?_⟩
  intro r hr hrd
  by_contra hr2
  have hrnd : ¬ r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
  have hrn := (hr.dvd_mul.mp (hrd.trans hprod)).resolve_left hrnd
  have hpr := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩) hr2
  obtain ⟨k, hk⟩ := hpp.odd_of_ne_two hp2
  have hsum : p + 1 = 2 * (k + 1) := by omega
  rw [hsum] at hrd
  have hrk := (hr.dvd_mul.mp hrd).resolve_left hrnd
  have hle := Nat.le_of_dvd (Nat.succ_pos k) hrk
  have := hpp.two_le
  omega
