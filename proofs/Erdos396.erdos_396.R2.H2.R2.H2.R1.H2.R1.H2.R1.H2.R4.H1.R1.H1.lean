import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R4_H1_R1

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

theorem OMA.aux_l7 : ∀ m : ℕ, 1 ≤ m →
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

theorem OMA.aux_g_succ (M : ℕ) :
    ((Finset.range (2 ^ (M + 1))).filter Nat.Prime).card ≤
      ((Finset.range (2 ^ M)).filter Nat.Prime).card +
        ((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter Nat.Prime).card := by
  have hsub : (Finset.range (2 ^ (M + 1))).filter Nat.Prime ⊆
      (Finset.range (2 ^ M)).filter Nat.Prime ∪ (Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter Nat.Prime := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    rcases Nat.lt_or_ge x (2 ^ M) with h | h
    · exact Or.inl ⟨h, hx.2⟩
    · exact Or.inr ⟨⟨h, hx.1⟩, hx.2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem OMA.aux_g_bound (M0 : ℕ) (h0 : 1 ≤ M0) (d : ℕ) :
    M0 * ((Finset.range (2 ^ (M0 + d + 1))).filter Nat.Prime).card ≤
      M0 * 2 ^ M0 + 4 * 2 ^ (M0 + d) := by
  induction d with
  | zero =>
    have h1 := OMA.aux_g_succ M0
    have h2 := OMA.aux_l7 M0 h0
    have h3 : ((Finset.range (2 ^ M0)).filter Nat.Prime).card ≤ 2 ^ M0 :=
      (Finset.card_filter_le _ _).trans (by simp)
    have h4 := Nat.mul_le_mul_left M0 h1
    have h5 := Nat.mul_le_mul_left M0 h3
    rw [Nat.mul_add] at h4
    simp only [add_zero]
    omega
  | succ d ih =>
    have h1 := OMA.aux_g_succ (M0 + d + 1)
    have h2 := OMA.aux_l7 (M0 + d + 1) (by omega)
    have h3 : M0 * ((Finset.Ico (2 ^ (M0 + d + 1)) (2 ^ (M0 + d + 1 + 1))).filter Nat.Prime).card ≤
        (M0 + d + 1) * ((Finset.Ico (2 ^ (M0 + d + 1)) (2 ^ (M0 + d + 1 + 1))).filter Nat.Prime).card :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 := Nat.mul_le_mul_left M0 h1
    rw [Nat.mul_add] at h4
    have e : (2 : ℕ) ^ (M0 + d + 1) = 2 * 2 ^ (M0 + d) := by rw [pow_succ]; ring
    have e' : M0 + (d + 1) + 1 = M0 + d + 1 + 1 := by ring
    have e'' : M0 + (d + 1) = M0 + d + 1 := by ring
    rw [e', e'']
    omega

theorem OMA.aux_main : ∀ K : ℕ, ∃ X₀ : ℕ, ∀ X ≥ X₀,
    K * ((Finset.range (X + 1)).filter Nat.Prime).card ≤ X := by
  intro K
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact ⟨0, fun X _ => by simp⟩
  refine ⟨2 ^ (10 * K + 1), fun X hX => ?_⟩
  have hXne : X ≠ 0 := by
    have : 0 < 2 ^ (10 * K + 1) := Nat.pow_pos (by norm_num)
    omega
  set M := Nat.log 2 X with hM
  have hlo : 2 ^ M ≤ X := Nat.pow_log_le_self 2 hXne
  have hhi : X < 2 ^ (M + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  have hMge : 10 * K + 1 ≤ M := (Nat.le_log_iff_pow_le (by norm_num) hXne).mpr hX
  obtain ⟨d, hd⟩ : ∃ d, M = 8 * K + d := ⟨M - 8 * K, by omega⟩
  have hb := OMA.aux_g_bound (8 * K) (by omega) d
  rw [← hd] at hb
  have hsub : ((Finset.range (X + 1)).filter Nat.Prime).card ≤
      ((Finset.range (2 ^ (M + 1))).filter Nat.Prime).card :=
    Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.range_subset_range.mpr (by omega)))
  have hk : K < 2 ^ K := Nat.lt_two_pow_self
  have hp1 : 2 ^ (9 * K + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp2 : (2 : ℕ) ^ (9 * K + 1) = 2 * (2 ^ K * 2 ^ (8 * K)) := by
    rw [← pow_add, pow_succ]; ring_nf
  have hp3 : K * 2 ^ (8 * K) ≤ 2 ^ K * 2 ^ (8 * K) := Nat.mul_le_mul_right _ hk.le
  have hsub' := Nat.mul_le_mul_left K hsub
  have hass : 8 * K * ((Finset.range (2 ^ (M + 1))).filter Nat.Prime).card
      = 8 * (K * ((Finset.range (2 ^ (M + 1))).filter Nat.Prime).card) := by ring
  have hass2 : 8 * K * 2 ^ (8 * K) = 8 * (K * 2 ^ (8 * K)) := by ring
  rw [hass, hass2] at hb
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R4_H1_R1.H1 := OMA.aux_main
