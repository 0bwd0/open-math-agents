import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2_H4_R1

theorem OMA.aux_prime_dvd_centralBinom {N p : ℕ} (hp : p.Prime) (h1 : N < p) (h2 : p ≤ 2 * N) :
    p ∣ N.centralBinom := by
  have h := Nat.choose_mul_factorial_mul_factorial (show N ≤ 2 * N by omega)
  have h3 : 2 * N - N = N := by omega
  rw [h3] at h
  have hd : p ∣ (2 * N).factorial := (Nat.Prime.dvd_factorial hp).mpr h2
  rw [← h] at hd
  have hn : ¬ p ∣ N.factorial := fun hc => absurd ((Nat.Prime.dvd_factorial hp).mp hc) (by omega)
  rcases (Nat.Prime.dvd_mul hp).mp hd with hd | hd
  · rcases (Nat.Prime.dvd_mul hp).mp hd with hd | hd
    · exact hd
    · exact absurd hd hn
  · exact absurd hd hn

theorem OMA.aux_main : ∀ m : ℕ, 1 ≤ m →
    m * ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime).card ≤ 2 * 2 ^ m := by
  intro m hm
  rcases Nat.lt_or_ge m 2 with h | h
  · have : m = 1 := by omega
    subst this
    decide
  · set S := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime with hS
    have hmem : ∀ p ∈ S, p.Prime ∧ 2 ^ m < p ∧ p ≤ 2 * 2 ^ m := by
      intro p hp
      rw [hS, Finset.mem_filter, Finset.mem_Ico] at hp
      obtain ⟨⟨h1, h2⟩, h3⟩ := hp
      refine ⟨h3, ?_, by rw [pow_succ] at h2; omega⟩
      rcases Nat.lt_or_eq_of_le h1 with h4 | h4
      · exact h4
      · exfalso
        rw [← h4] at h3
        have e2 : 2 = 2 ^ m :=
          (Nat.prime_dvd_prime_iff_eq Nat.prime_two h3).mp (dvd_pow_self 2 (by omega))
        have e4 : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h
        omega
    have hdvd : ∏ p ∈ S, p ∣ (2 ^ m).centralBinom :=
      Finset.prod_primes_dvd _ (fun p hp => (hmem p hp).1.prime)
        (fun p hp => OMA.aux_prime_dvd_centralBinom (hmem p hp).1 (hmem p hp).2.1 (hmem p hp).2.2)
    have hle : ∏ p ∈ S, p ≤ (2 ^ m).centralBinom :=
      Nat.le_of_dvd (Nat.centralBinom_pos _) hdvd
    have hlow : (2 ^ m) ^ S.card ≤ ∏ p ∈ S, p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod' (fun p hp => (hmem p hp).2.1.le)
    have hup : (2 ^ m).centralBinom ≤ 2 ^ (2 * 2 ^ m) := Nat.choose_le_two_pow _ _
    have hfin : 2 ^ (m * S.card) ≤ 2 ^ (2 * 2 ^ m) := by
      rw [pow_mul]; exact hlow.trans (hle.trans hup)
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hfin

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2_H4_R1.H2 := OMA.aux_main
