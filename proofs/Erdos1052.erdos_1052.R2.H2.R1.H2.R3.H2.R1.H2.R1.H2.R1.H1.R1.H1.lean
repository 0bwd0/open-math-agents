import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1

/-! Proof of H1 for Erdos 1052 reduction. -/

open scoped BigOperators

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro d c A T hd hd2 hdT hc hT hdiv he
  obtain ⟨u, hcu⟩ := hdiv
  have hc_ne : c ≠ 0 := hc.ne'
  have hP_ne : ∏ p ∈ T, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).1.ne_zero
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, Nat.mul_zero] at hcu
    exact hP_ne hcu
  have hsq_prod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert a s ha ih =>
      intro hS
      have ha_prime : a.Prime := hS a (Finset.mem_insert_self a s)
      have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
      rw [Finset.prod_insert ha]
      refine Nat.squarefree_mul_iff.mpr ⟨?_, ha_prime.squarefree, ih hs_prime⟩
      refine ha_prime.coprime_iff_not_dvd.mpr fun hdvd => ?_
      obtain ⟨p, hps, hap⟩ := (ha_prime.prime.dvd_finsetProd_iff _).mp hdvd
      rcases (Nat.dvd_prime (hs_prime p hps)).mp hap with h1 | rfl
      · exact ha_prime.ne_one h1
      · exact ha hps
  have hP_sq : Squarefree (∏ p ∈ T, p) := hsq_prod T (fun p hp => (hT p hp).1)
  have hcu_sq : Squarefree (c * u) := hcu ▸ hP_sq
  obtain ⟨hcop_cu, _, hu_sq⟩ := Nat.squarefree_mul_iff.mp hcu_sq
  have hcop_ud : Nat.Coprime u d := by
    refine (hd.coprime_iff_not_dvd.mpr fun hdu => ?_).symm
    have hdP : d ∣ ∏ p ∈ T, p := by
      rw [hcu]
      exact dvd_mul_of_dvd_right hdu c
    obtain ⟨p, hpT, hdp⟩ := (hd.prime.dvd_finsetProd_iff _).mp hdP
    rcases (Nat.dvd_prime (hT p hpT).1).mp hdp with h1 | rfl
    · exact hd.ne_one h1
    · exact hdT hpT
  have hcop_udc : Nat.Coprime u (d * c) := hcop_ud.mul_right hcop_cu.symm
  have hT_eq : (∏ p ∈ T, p).primeFactors = T := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, hP_ne, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hpdvd⟩
      obtain ⟨q, hqT, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpdvd
      rcases (Nat.dvd_prime (hT q hqT).1).mp hpq with h1 | rfl
      · exact (hp.ne_one h1).elim
      · exact hqT
    · intro hpT
      exact ⟨(hT p hpT).1, Finset.dvd_prod_of_mem _ hpT⟩
  have hT_union : T = c.primeFactors ∪ u.primeFactors := by
    rw [← hT_eq, hcu, Nat.primeFactors_mul hc_ne hu_ne]
  have hdisj : Disjoint c.primeFactors u.primeFactors := hcop_cu.disjoint_primeFactors
  have hprod_shift :
      ∏ p ∈ T, (1 + p) =
        (∏ p ∈ c.primeFactors, (1 + p)) * (∏ p ∈ u.primeFactors, (1 + p)) := by
    rw [hT_union, Finset.prod_union hdisj]
  have heq :
      (1 + d) * (∏ p ∈ c.primeFactors, (1 + p)) * (∏ p ∈ u.primeFactors, (1 + p)) = A * u := by
    rw [hprod_shift, hcu] at he
    have he' :
        c * ((1 + d) * (∏ p ∈ c.primeFactors, (1 + p)) * (∏ p ∈ u.primeFactors, (1 + p))) =
          c * (A * u) := by
      linarith
    exact Nat.mul_left_cancel hc he'
  have hlt : ∀ p x : ℕ, p.Prime → p ≠ 2 → x.Prime → x ≠ 2 → p ∣ 1 + x → p < x := by
    intro p x hp hp2 hx hx2 hpx
    have hx_odd : Odd x := hx.odd_of_ne_two hx2
    have h2_dvd : 2 ∣ 1 + x := by
      obtain ⟨m, rfl⟩ := hx_odd
      exact ⟨m + 1, by omega⟩
    have hcop2p : Nat.Coprime 2 p := by
      refine Nat.prime_two.coprime_iff_not_dvd.mpr fun h2p => ?_
      rcases (Nat.dvd_prime hp).mp h2p with h1 | h2
      · omega
      · exact hp2 h2.symm
    have h2p_dvd : 2 * p ∣ 1 + x := hcop2p.mul_dvd_of_dvd_of_dvd h2_dvd hpx
    have h2p_le : 2 * p ≤ 1 + x := Nat.le_of_dvd (by omega) h2p_dvd
    have hp_two : 2 ≤ p := hp.two_le
    omega
  have hbound_aux :
      ∀ k, ∀ p ∈ u.primeFactors, u - p = k → ∃ r ∈ (d * c).primeFactors, p < r := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro p hp hk
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_u : p ∣ u := Nat.dvd_of_mem_primeFactors hp
      have hpT : p ∈ T := by
        rw [hT_union]
        exact Finset.mem_union_right _ hp
      have hp2 : p ≠ 2 := (hT p hpT).2
      have hp_dvd_lhs :
          p ∣ (1 + d) * (∏ q ∈ c.primeFactors, (1 + q)) *
            (∏ q ∈ u.primeFactors, (1 + q)) := by
        rw [heq]
        exact dvd_mul_of_dvd_right hp_dvd_u A
      rcases hp_prime.dvd_mul.mp hp_dvd_lhs with h1 | h2
      · rcases hp_prime.dvd_mul.mp h1 with hpd | hpc
        · refine ⟨d, ?_, hlt p d hp_prime hp2 hd hd2 hpd⟩
          exact Nat.mem_primeFactors.mpr ⟨hd, dvd_mul_right d c, mul_ne_zero hd.ne_zero hc_ne⟩
        · obtain ⟨q, hqc, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hpc
          have hqT : q ∈ T := by
            rw [hT_union]
            exact Finset.mem_union_left _ hqc
          refine ⟨q, ?_, hlt p q hp_prime hp2 (hT q hqT).1 (hT q hqT).2 hpq⟩
          exact Nat.mem_primeFactors.mpr
            ⟨(hT q hqT).1, dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hqc) d,
             mul_ne_zero hd.ne_zero hc_ne⟩
      · obtain ⟨q, hqu, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp h2
        have hqT : q ∈ T := by
          rw [hT_union]
          exact Finset.mem_union_right _ hqu
        have hp_lt_q : p < q := hlt p q hp_prime hp2 (hT q hqT).1 (hT q hqT).2 hpq
        have hq_le_u : q ≤ u :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero hu_ne) (Nat.dvd_of_mem_primeFactors hqu)
        have hlt_k : u - q < k := by omega
        obtain ⟨r, hr, hqr⟩ := ih (u - q) hlt_k q hqu rfl
        exact ⟨r, hr, lt_trans hp_lt_q hqr⟩
  exact ⟨u, hu_sq, hcop_udc, fun p hp => hbound_aux (u - p) p hp rfl, hcu.symm, heq⟩
