-- Credit: @Qwer2077
import OMAReductions.R_oeis_a068494_R1_H3_R1

private lemma split_minFac {n : ℕ} (hn : 1 < n) (hsq : Squarefree n) :
    ∃ p m : ℕ, p.Prime ∧ p = n.minFac ∧ n = p * m ∧ 0 < m ∧ ¬ p ∣ m ∧ Squarefree m ∧
      n.primeFactors.card = m.primeFactors.card + 1 ∧
      n.totient = (p - 1) * m.totient := by
  set p := n.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ n := Nat.minFac_dvd n
  set m := n / p
  have hnm : n = p * m := (Nat.mul_div_cancel' hpd).symm
  have hmpos : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hnm
    omega
  have hpnd : ¬ p ∣ m := by
    intro hpm
    have hpp : p * p ∣ n := by
      rw [hnm]
      exact mul_dvd_mul_left p hpm
    exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))
  have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpnd
  have hsqm : Squarefree m := fun d hd => hsq d (hd.trans ⟨p, by rw [hnm, mul_comm]⟩)
  have hpf : n.primeFactors = insert p m.primeFactors := by
    rw [hnm, Nat.primeFactors_mul hp.ne_zero hmpos.ne', hp.primeFactors]
    ext x
    simp
  have hpnotmem : p ∉ m.primeFactors := by
    intro hmem
    exact hpnd (Nat.dvd_of_mem_primeFactors hmem)
  have hcard : n.primeFactors.card = m.primeFactors.card + 1 := by
    rw [hpf, Finset.card_insert_of_notMem hpnotmem]
  have htot : n.totient = (p - 1) * m.totient := by
    rw [hnm, Nat.totient_mul hcop, Nat.totient_prime hp]
  exact ⟨p, m, hp, rfl, hnm, hmpos, hpnd, hsqm, hcard, htot⟩

private lemma odd_prime_ge_three {p : ℕ} (hp : p.Prime) (ho : Odd p) : 3 ≤ p := by
  have h2 := hp.two_le
  rcases ho with ⟨t, ht⟩
  omega

theorem OMA.solution : OMA.R_oeis_a068494_R1_H3_R1.H1 := by
  intro n hn ho hsq hcard hmod
  obtain ⟨p, m, hp, hpmin, hnm, hmpos, hpnd, hsqm, hcard1, htot1⟩ := split_minFac (by omega) hsq
  have hop : Odd p := by rw [hnm] at ho; exact (Nat.odd_mul.mp ho).1
  have hom : Odd m := by rw [hnm] at ho; exact (Nat.odd_mul.mp ho).2
  have hp3 : 3 ≤ p := odd_prime_ge_three hp hop
  by_cases hm1 : m = 1
  · rw [hnm, hm1, mul_one]; exact hp
  · obtain ⟨q, r, hq, hqmin, hmr, hrpos, hqnd, hsqr, hcard2, htot2⟩ := split_minFac (by omega) hsqm
    have hoq : Odd q := by rw [hmr] at hom; exact (Nat.odd_mul.mp hom).1
    have hor : Odd r := by rw [hmr] at hom; exact (Nat.odd_mul.mp hom).2
    have hpq_le : p ≤ q := by
      rw [hpmin]
      apply Nat.minFac_le_of_dvd hq.two_le
      rw [hnm, hmr]
      exact ⟨p * r, by ring⟩
    have hpq_ne : p ≠ q := by
      intro heq
      apply hpnd
      rw [heq, hmr]
      exact dvd_mul_right q r
    have hpq : p < q := by omega
    have hq5 : 5 ≤ q := by
      rcases hoq with ⟨t, ht⟩
      omega
    by_cases hr1 : r = 1
    · exfalso
      have hneq : n = p * q := by rw [hnm, hmr, hr1, mul_one]
      have hteq : n.totient = (p - 1) * (q - 1) := by
        rw [htot1, htot2, hr1, Nat.totient_one, mul_one]
      obtain ⟨k, hdiv⟩ : ∃ k : ℕ, n.totient * k + n % n.totient = n :=
        ⟨n / n.totient, Nat.div_add_mod n n.totient⟩
      rw [hmod, hteq, hneq] at hdiv
      rcases k with _ | _ | k
      · rw [mul_zero, zero_add] at hdiv
        have : 15 ≤ p * q := Nat.mul_le_mul hp3 hq5
        omega
      · simp only [zero_add, mul_one] at hdiv
        clear hnm hmr htot1 htot2 hcard1 hcard2 hneq hteq hmod hsq hsqm hsqr hpmin hqmin
        zify [show 1 ≤ p by omega, show 1 ≤ q by omega] at hdiv
        nlinarith
      · have hge : 2 * ((p - 1) * (q - 1)) + 1 ≤ p * q := by
          have : (p - 1) * (q - 1) * 2 ≤ (p - 1) * (q - 1) * (k + 1 + 1) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        clear hnm hmr htot1 htot2 hcard1 hcard2 hneq hteq hmod hsq hsqm hsqr hpmin hqmin hdiv
        zify [show 1 ≤ p by omega, show 1 ≤ q by omega] at hge
        nlinarith
    · exfalso
      obtain ⟨s, t, hs, _, hrt, htpos, _, _, hcard3, _⟩ := split_minFac (by omega) hsqr
      have htcard : t.primeFactors.card = 0 := by omega
      have ht1 : t = 1 := by
        by_contra hne
        have htm : t.minFac ∈ t.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne, Nat.minFac_dvd t, htpos.ne'⟩
        have := Finset.card_pos.mpr ⟨t.minFac, htm⟩
        omega
      have hr : r.Prime := by rw [hrt, ht1, mul_one]; exact hs
      have hqr_le : q ≤ r := by
        rw [hqmin]
        apply Nat.minFac_le_of_dvd hr.two_le
        rw [hmr]
        exact dvd_mul_left r q
      have hqr_ne : q ≠ r := by
        intro heq; apply hqnd; rw [heq]
      have hqr : q < r := by omega
      have hr7 : 7 ≤ r := by
        rcases hor with ⟨u, hu⟩
        omega
      have hneq : n = p * q * r := by rw [hnm, hmr]; ring
      have hteq : n.totient = (p - 1) * (q - 1) * (r - 1) := by
        rw [htot1, htot2, Nat.totient_prime hr]; ring
      obtain ⟨k, hdiv⟩ : ∃ k : ℕ, n.totient * k + n % n.totient = n :=
        ⟨n / n.totient, Nat.div_add_mod n n.totient⟩
      rw [hmod, hteq, hneq] at hdiv
      have hp_ineq : 2 * p ≤ 3 * (p - 1) := by omega
      have hq_ineq : 4 * q ≤ 5 * (q - 1) := by omega
      have hr_ineq : 6 * r ≤ 7 * (r - 1) := by omega
      have hprod_ineq : 48 * (p * q * r) ≤ 105 * ((p - 1) * (q - 1) * (r - 1)) := by
        calc 48 * (p * q * r) = (2 * p) * (4 * q) * (6 * r) := by ring
          _ ≤ (3 * (p - 1)) * (5 * (q - 1)) * (7 * (r - 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hp_ineq hq_ineq) hr_ineq
          _ = 105 * ((p - 1) * (q - 1) * (r - 1)) := by ring
      rcases k with _ | _ | _ | k
      · rw [mul_zero, zero_add] at hdiv
        have : 15 ≤ p * q := Nat.mul_le_mul hp3 hq5
        have : 105 ≤ p * q * r := Nat.mul_le_mul this hr7
        omega
      · simp only [zero_add, mul_one] at hdiv
        have h1' : (p - 1) * (q - 1) ≤ p * q := Nat.mul_le_mul (by omega) (by omega)
        have h2' : (p - 1) * (q - 1) * (r - 1) + (p - 1) * (q - 1) = (p - 1) * (q - 1) * r := by
          rw [← Nat.mul_succ]; congr 1; omega
        have h3' : 2 ≤ (p - 1) * (q - 1) := by
          calc 2 = 2 * 1 := rfl
            _ ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
        have h4' : (p - 1) * (q - 1) * r ≤ p * q * r := Nat.mul_le_mul_right r h1'
        omega
      · by_cases hp5 : 5 ≤ p
        · have hq7 : 7 ≤ q := by rcases hoq with ⟨u, hu⟩; omega
          have hr9 : 9 ≤ r := by rcases hor with ⟨u, hu⟩; omega
          have hr_ne9 : r ≠ 9 := by intro h9; rw [h9] at hr; exact (by decide : ¬ Nat.Prime 9) hr
          have hr11 : 11 ≤ r := by rcases hor with ⟨u, hu⟩; omega
          have hp' : 4 * p ≤ 5 * (p - 1) := by omega
          have hq' : 6 * q ≤ 7 * (q - 1) := by omega
          have hr' : 10 * r ≤ 11 * (r - 1) := by omega
          have hprod' : 240 * (p * q * r) ≤ 385 * ((p - 1) * (q - 1) * (r - 1)) := by
            calc 240 * (p * q * r) = (4 * p) * (6 * q) * (10 * r) := by ring
              _ ≤ (5 * (p - 1)) * (7 * (q - 1)) * (11 * (r - 1)) :=
                Nat.mul_le_mul (Nat.mul_le_mul hp' hq') hr'
              _ = 385 * ((p - 1) * (q - 1) * (r - 1)) := by ring
          omega
        · have hp_eq3 : p = 3 := by rcases hop with ⟨u, hu⟩; omega
          rw [hp_eq3] at hdiv
          have h11 : (q - 4) * (r - 4) = 11 := by
            clear hnm hmr hrt htot1 htot2 hcard1 hcard2 hcard3 hneq hteq hmod hsq hsqm hsqr hpmin hqmin hprod_ineq
            zify [show 1 ≤ q by omega, show 1 ≤ r by omega, show 4 ≤ q by omega, show 4 ≤ r by omega] at hdiv ⊢
            nlinarith
          have hqle7 : q ≤ 7 := by
            by_contra hgt
            have : 4 * 4 ≤ (q - 4) * (r - 4) := Nat.mul_le_mul (by omega) (by omega)
            omega
          interval_cases q
          · have hr15 : r = 15 := by omega
            rw [hr15] at hr
            exact (by decide : ¬ Nat.Prime 15) hr
          · omega
          · omega
      · have h3 : (p - 1) * (q - 1) * (r - 1) * 3 ≤ (p - 1) * (q - 1) * (r - 1) * (k + 1 + 1 + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hpos : 1 ≤ (p - 1) * (q - 1) * (r - 1) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        omega
