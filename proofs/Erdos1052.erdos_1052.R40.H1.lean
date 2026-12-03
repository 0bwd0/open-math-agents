import OMAReductions.R_Erdos1052_erdos_1052_R40

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R40.H1 := by
  have hpart1 : ∀ x : ℕ, 1 ≤ x →
      1 + 4 * x ^ 4 = ((2 * x ^ 2 + 1) - 2 * x) * (2 * x ^ 2 + 2 * x + 1) ∧
      Nat.Coprime ((2 * x ^ 2 + 1) - 2 * x) (2 * x ^ 2 + 2 * x + 1) ∧
      (∀ r : ℕ, r.Prime → r ∣ 1 + 4 * x ^ 4 → r % 4 = 1) ∧
      (2 ≤ x → ∃ r₁ r₂ : ℕ, r₁.Prime ∧ r₂.Prime ∧ r₁ ≠ r₂ ∧
        r₁ ∣ (2 * x ^ 2 + 1) - 2 * x ∧ r₂ ∣ 2 * x ^ 2 + 2 * x + 1 ∧
        r₁ % 4 = 1 ∧ r₂ % 4 = 1) := by
    intro x hx
    have hle : 2 * x ≤ 2 * x ^ 2 + 1 := by nlinarith
    have hid : 1 + 4 * x ^ 4 = ((2 * x ^ 2 + 1) - 2 * x) * (2 * x ^ 2 + 2 * x + 1) := by
      zify [hle]; ring
    have hcop : Nat.Coprime ((2 * x ^ 2 + 1) - 2 * x) (2 * x ^ 2 + 2 * x + 1) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set a := (2 * x ^ 2 + 1) - 2 * x
      set b := 2 * x ^ 2 + 2 * x + 1
      set g := Nat.gcd a b
      have hga : g ∣ a := Nat.gcd_dvd_left a b
      have hgb : g ∣ b := Nat.gcd_dvd_right a b
      have hodd : ¬ 2 ∣ b := by
        intro ⟨k, hk⟩; dsimp only [b] at hk; omega
      have hg2 : ¬ 2 ∣ g := fun h => hodd (h.trans hgb)
      have hcop4 : Nat.Coprime g 4 := by
        have hg2c : Nat.Coprime g 2 :=
          (Nat.coprime_comm.mpr ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hg2))
        simpa using hg2c.pow_right 2
      have hsub : b - a = 4 * x := by dsimp only [a, b]; omega
      have hg4x : g ∣ 4 * x := by
        rw [← hsub]
        exact Nat.dvd_sub hgb hga
      have hgx : g ∣ x := hcop4.dvd_of_dvd_mul_left hg4x
      have hg2x : g ∣ 2 * x ^ 2 + 2 * x := by
        have : 2 * x ^ 2 + 2 * x = x * (2 * x + 2) := by ring
        rw [this]
        exact hgx.mul_right _
      have hg1 : g ∣ 1 := by
        have : g ∣ (2 * x ^ 2 + 2 * x) + 1 := hgb
        exact (Nat.dvd_add_right hg2x).mp this
      exact Nat.eq_one_of_dvd_one hg1
    have hmod4 : ∀ r : ℕ, r.Prime → r ∣ 1 + 4 * x ^ 4 → r % 4 = 1 := by
      intro r hr hrdvd
      have hr2 : r ≠ 2 := by
        intro h2; subst h2
        obtain ⟨k, hk⟩ := hrdvd
        omega
      haveI : Fact r.Prime := ⟨hr⟩
      have hsq : IsSquare (-1 : ZMod r) := by
        refine ⟨(2 * x ^ 2 : ZMod r), ?_⟩
        have hz : ((1 + 4 * x ^ 4 : ℕ) : ZMod r) = 0 :=
          (ZMod.natCast_eq_zero_iff (1 + 4 * x ^ 4) r).mpr hrdvd
        push_cast at hz
        linear_combination -hz
      have hne3 : r % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
      have hodd : r % 2 = 1 := by
        rcases hr.eq_two_or_odd with h2 | hodd
        · exact absurd h2 hr2
        · exact hodd
      omega
    refine ⟨hid, hcop, hmod4, fun hx2 => ?_⟩
    set a := (2 * x ^ 2 + 1) - 2 * x
    set b := 2 * x ^ 2 + 2 * x + 1
    have ha2 : 2 ≤ a := by dsimp only [a]; zify [hle]; nlinarith
    have hb2 : 2 ≤ b := by dsimp only [b]; nlinarith
    let r₁ := a.minFac
    let r₂ := b.minFac
    have hr1p : r₁.Prime := Nat.minFac_prime (by omega)
    have hr2p : r₂.Prime := Nat.minFac_prime (by omega)
    have hr1a : r₁ ∣ a := Nat.minFac_dvd a
    have hr2b : r₂ ∣ b := Nat.minFac_dvd b
    have hrne : r₁ ≠ r₂ := by
      intro heq
      have h1 : r₁ ∣ 1 := by
        have := Nat.dvd_gcd hr1a (heq ▸ hr2b)
        rwa [hcop.gcd_eq_one] at this
      exact hr1p.not_dvd_one h1
    refine ⟨r₁, r₂, hr1p, hr2p, hrne, hr1a, hr2b,
      hmod4 r₁ hr1p (hr1a.trans ⟨b, hid⟩),
      hmod4 r₂ hr2p (hr2b.trans ⟨a, by rw [hid, mul_comm]⟩)⟩
  refine ⟨hpart1, ?_⟩
  intro n hn h4 hprod hmod
  set a := n.factorization 2
  have ha_eq : a = 4 * (a / 4) + 2 := by omega
  have hk1 : 1 ≤ a / 4 := by omega
  set x := 2 ^ (a / 4)
  have hx2 : 2 ≤ x := by
    have : 2 ^ 1 ≤ 2 ^ (a / 4) := Nat.pow_le_pow_right (by decide) hk1
    simpa [x] using this
  have h2a_eq : 1 + 2 ^ a = 1 + 4 * x ^ 4 := by
    conv_lhs => rw [ha_eq, pow_add, mul_comm 4 (a / 4), pow_mul]
    dsimp only [x]; ring
  obtain ⟨hid, hcop, _, hdual⟩ := hpart1 x (by omega)
  obtain ⟨r₁, r₂, hr1p, hr2p, hrne, hr1a, hr2b, hr1m, hr2m⟩ := hdual hx2
  have hr12_dvd : r₁ * r₂ ∣ 1 + 2 ^ a := by
    rw [h2a_eq, hid]
    exact mul_dvd_mul hr1a hr2b
  have hn0 : n ≠ 0 := hn.ne'
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn0⟩
    have : 2 ^ 1 ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
    exact (by simpa using this : 2 ∣ 2 ^ a).trans (Nat.ordProj_dvd n 2)
  have h12a_dvd : 1 + 2 ^ a ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hmem : ∀ r : ℕ, r.Prime → r % 4 = 1 → r ∣ 1 + 2 ^ a → r ∈ n.primeFactors := by
    intro r hr hrm hrd
    rw [Nat.mem_primeFactors]
    refine ⟨hr, ?_, hn0⟩
    have hcop2 : Nat.Coprime r 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro ⟨k, hk⟩; omega
    exact hcop2.dvd_of_dvd_mul_left (hrd.trans h12a_dvd)
  exact ⟨r₁, hmem r₁ hr1p hr1m ((dvd_mul_right r₁ r₂).trans hr12_dvd),
    r₂, hmem r₂ hr2p hr2m ((dvd_mul_left r₂ r₁).trans hr12_dvd),
    hrne, hr1m, hr2m, hr12_dvd⟩
