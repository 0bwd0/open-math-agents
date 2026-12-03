import OMAReductions.R_Erdos1052_erdos_1052_R37

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R37.H1 := by
  have hpart1 : ∀ x : ℕ, 2 ≤ x →
      1 + x ^ 3 = (1 + x) * (x ^ 2 - x + 1) ∧
      (x ^ 2 - x + 1).factorization 3 = (if x % 3 = 2 then 1 else 0) ∧
      (∀ r : ℕ, r.Prime → r ∣ x ^ 2 - x + 1 → r = 3 ∨ r % 6 = 1) ∧
      (3 ≤ x → ∃ r : ℕ, r.Prime ∧ r ∣ x ^ 2 - x + 1 ∧ r % 6 = 1) := by
    intro x hx
    have hle : x ≤ x ^ 2 := by nlinarith
    have hid : 1 + x ^ 3 = (1 + x) * (x ^ 2 - x + 1) := by zify [hle]; ring
    have hv3 : (x ^ 2 - x + 1).factorization 3 = (if x % 3 = 2 then 1 else 0) := by
      split_ifs with h2
      · set k := x / 3
        have hxk : x = 3 * k + 2 := by omega
        have hval : x ^ 2 - x + 1 = 3 * (3 * k ^ 2 + 3 * k + 1) := by
          zify [hle]; rw [hxk]; push_cast; ring
        have hnd : ¬ 3 ∣ 3 * k ^ 2 + 3 * k + 1 := by intro ⟨t, ht⟩; omega
        rw [hval, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_three,
          Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
      · apply Nat.factorization_eq_zero_of_not_dvd
        have hcases : x % 3 = 0 ∨ x % 3 = 1 := by omega
        rcases hcases with h0 | h1
        · set k := x / 3
          have hxk : x = 3 * k := by omega
          have hval : x ^ 2 - x + 1 = 3 * (3 * k ^ 2 - k) + 1 := by
            have h3k : k ≤ 3 * k ^ 2 := by nlinarith
            zify [hle, h3k]; rw [hxk]; push_cast; ring
          rw [hval]; intro ⟨t, ht⟩; omega
        · set k := x / 3
          have hxk : x = 3 * k + 1 := by omega
          have hval : x ^ 2 - x + 1 = 3 * (3 * k ^ 2 + k) + 1 := by
            zify [hle]; rw [hxk]; push_cast; ring
          rw [hval]; intro ⟨t, ht⟩; omega
    have hmod6 : ∀ r : ℕ, r.Prime → r ∣ x ^ 2 - x + 1 → r = 3 ∨ r % 6 = 1 := by
      intro r hr hrdvd
      by_cases hr3 : r = 3
      · exact Or.inl hr3
      right
      have hr2 : r ≠ 2 := by
        intro h2; subst h2
        have hodd : (x ^ 2 - x + 1) % 2 = 1 := by
          have : x % 2 = 0 ∨ x % 2 = 1 := by omega
          rcases this with h0 | h1
          · set k := x / 2; have hxk : x = 2 * k := by omega
            have hv : x ^ 2 - x + 1 = 2 * (2 * k ^ 2 - k) + 1 := by
              have : k ≤ 2 * k ^ 2 := by nlinarith
              zify [hle, this]; rw [hxk]; push_cast; ring
            omega
          · set k := x / 2; have hxk : x = 2 * k + 1 := by omega
            have hv : x ^ 2 - x + 1 = 2 * (2 * k ^ 2 + k) + 1 := by
              zify [hle]; rw [hxk]; push_cast; ring
            omega
        obtain ⟨t, ht⟩ := hrdvd; omega
      haveI : Fact r.Prime := ⟨hr⟩
      have hpoly : ((x : ZMod r) ^ 2 - (x : ZMod r) + 1) = 0 := by
        have hz : ((x ^ 2 - x + 1 : ℕ) : ZMod r) = 0 :=
          (ZMod.natCast_eq_zero_iff (x ^ 2 - x + 1) r).mpr hrdvd
        have heq : ((x ^ 2 - x + 1 : ℕ) : ℤ) = (x : ℤ) ^ 2 - (x : ℤ) + 1 := by zify [hle]
        have hz' : (((x ^ 2 - x + 1 : ℕ) : ℤ) : ZMod r) = 0 := by simpa using hz
        rw [heq] at hz'; push_cast at hz'; exact hz'
      have hcub : (-(x : ZMod r)) ^ 3 = 1 := by linear_combination -((x : ZMod r) + 1) * hpoly
      have hne0 : (-(x : ZMod r)) ≠ 0 := by
        intro h0; rw [h0] at hcub; norm_num at hcub
      have hne1 : (-(x : ZMod r)) ≠ 1 := by
        intro h1
        have hx1 : (x : ZMod r) = -1 := by linear_combination -h1
        rw [hx1] at hpoly
        have h30 : (3 : ZMod r) = 0 := by linear_combination hpoly
        have hr_dvd_3 : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp (by simpa using h30)
        exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hr_dvd_3)
      let u : (ZMod r)ˣ := Units.mk0 (-(x : ZMod r)) hne0
      have hu3 : u ^ 3 = 1 := by ext; simpa [u] using hcub
      have hu1 : u ≠ 1 := by intro h; apply hne1; exact congrArg Units.val h
      have hord : orderOf u = 3 := by
        have hdvd := orderOf_dvd_of_pow_eq_one hu3
        rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
        · exact absurd (orderOf_eq_one_iff.mp h1) hu1
        · exact h3
      have h3dvd : 3 ∣ r - 1 := by
        have hd := orderOf_dvd_card (x := u)
        rw [hord, ZMod.card_units_eq_totient, Nat.totient_prime hr] at hd
        exact hd
      have hrodd : r % 2 = 1 := by
        rcases hr.eq_two_or_odd with h2 | hodd
        · exact absurd h2 hr2
        · exact hodd
      omega
    refine ⟨hid, hv3, hmod6, fun hx3 => ?_⟩
    set M := x ^ 2 - x + 1
    have hM7 : 7 ≤ M := by dsimp only [M]; zify [hle]; nlinarith
    set q := M / 3 ^ (M.factorization 3)
    have hq_mul : 3 ^ (M.factorization 3) * q = M := Nat.mul_div_cancel' (Nat.ordProj_dvd M 3)
    have h3le : 3 ^ (M.factorization 3) ≤ 3 := by
      have : M.factorization 3 ≤ 1 := by rw [hv3]; split_ifs <;> omega
      calc 3 ^ M.factorization 3 ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) this
        _ = 3 := by norm_num
    have hq2 : 2 ≤ q := by nlinarith
    have hq3 : ¬ 3 ∣ q := Nat.not_dvd_ordCompl Nat.prime_three (by omega)
    let r := q.minFac
    have hrp : r.Prime := Nat.minFac_prime (by omega)
    have hrq : r ∣ q := Nat.minFac_dvd q
    have hrM : r ∣ M := hrq.trans ⟨3 ^ M.factorization 3, by linarith⟩
    have hrne3 : r ≠ 3 := fun h => hq3 (h ▸ hrq)
    exact ⟨r, hrp, hrM, (hmod6 r hrp hrM).resolve_left hrne3⟩
  refine ⟨hpart1, ?_⟩
  intro n hn h4 hprod hdiv3
  have hn0 : n ≠ 0 := hn.ne'
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn0⟩
    exact (by simpa using Nat.pow_dvd_pow 2 (by omega : 1 ≤ n.factorization 2) :
      2 ∣ 2 ^ n.factorization 2).trans (Nat.ordProj_dvd n 2)
  have hfrom : ∀ (p : ℕ), p ∈ n.primeFactors → 3 ∣ n.factorization p →
      3 ≤ p ^ (n.factorization p / 3) → ∃ r ∈ n.primeFactors, r % 6 = 1 := by
    intro p hp h3d hx3
    set x := p ^ (n.factorization p / 3)
    obtain ⟨hid, _, _, hex⟩ := hpart1 x (by omega)
    obtain ⟨r, hrp, hrd, hrm⟩ := hex hx3
    have hpeq : 1 + p ^ n.factorization p = 1 + x ^ 3 := by
      obtain ⟨k, hk⟩ := h3d
      have hdiv : n.factorization p / 3 = k := by omega
      rw [hk]; dsimp only [x]; rw [hdiv, pow_mul]; ring
    have hr2n : r ∣ 2 * n := by
      have h1 : r ∣ 1 + p ^ n.factorization p := by
        rw [hpeq, hid]; exact hrd.trans (dvd_mul_left _ _)
      exact h1.trans (by rw [← hprod]; exact Finset.dvd_prod_of_mem _ hp)
    have hcop : Nat.Coprime r 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro ⟨t, ht⟩; omega
    exact ⟨r, Nat.mem_primeFactors.mpr ⟨hrp, hcop.dvd_of_dvd_mul_left hr2n, hn0⟩, hrm⟩
  rcases hdiv3 with h32 | ⟨p, hp, h3p⟩
  · have h2k : 2 ≤ n.factorization 2 / 3 := by omega
    have hx3 : 3 ≤ 2 ^ (n.factorization 2 / 3) := by
      have : 2 ^ 2 ≤ 2 ^ (n.factorization 2 / 3) := Nat.pow_le_pow_right (by decide) h2k
      omega
    exact hfrom 2 h2mem h32 hx3
  · have hpm := Finset.mem_of_mem_erase hp
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hpne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hp3 : 3 ≤ p := by have := hpp.two_le; omega
    have h1e : 1 ≤ n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors hpm)
    have hk1 : 1 ≤ n.factorization p / 3 := by obtain ⟨k, hk⟩ := h3p; omega
    have hx3 : 3 ≤ p ^ (n.factorization p / 3) := by
      have : p ^ 1 ≤ p ^ (n.factorization p / 3) := Nat.pow_le_pow_right hpp.pos hk1
      rw [pow_one] at this; omega
    exact hfrom p hpm h3p hx3
