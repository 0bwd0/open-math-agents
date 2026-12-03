import OMAReductions.R_Erdos1052_erdos_1052_R33

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R33.H1 := by
  have hpart1 : ∀ a r : ℕ, 1 ≤ a → r.Prime → r ∣ 1 + 2 ^ a →
      (r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5) ∧
      (r % 8 = 3 → a % 2 = 1) ∧
      (r % 8 = 5 → a % 4 = 2) ∧
      (4 ∣ a → r % 8 = 1) := by
    intro a r ha hr hrd
    have hr2 : r ≠ 2 := by
      intro h2; subst h2
      have h2a : 2 ∣ 2 ^ a := (by simpa using Nat.pow_dvd_pow 2 ha : 2 ∣ 2 ^ a)
      exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_left h2a).mp hrd)
    have hrodd : r % 2 = 1 := by
      rcases hr.eq_two_or_odd with h2 | hodd
      · exact absurd h2 hr2
      · exact hodd
    haveI : Fact r.Prime := ⟨hr⟩
    have hz : (2 : ZMod r) ^ a = -1 := by
      have h0 : ((1 + 2 ^ a : ℕ) : ZMod r) = 0 :=
        (ZMod.natCast_eq_zero_iff (1 + 2 ^ a) r).mpr hrd
      push_cast at h0
      linear_combination h0
    have h4div : 4 ∣ a → r % 8 = 1 := by
      rintro ⟨k, hk⟩
      have h2k4 : ((2 : ZMod r) ^ k) ^ 4 = -1 := by
        rw [← pow_mul, mul_comm, ← hk]; exact hz
      have h2k_ne0 : (2 : ZMod r) ^ k ≠ 0 := by
        intro h0; rw [h0] at h2k4; norm_num at h2k4
      let u : (ZMod r)ˣ := Units.mk0 ((2 : ZMod r) ^ k) h2k_ne0
      have hu4 : u ^ 4 = -1 := by ext; simpa [u] using h2k4
      have hu8 : u ^ 8 = 1 := by
        calc u ^ 8 = (u ^ 4) ^ 2 := by rw [← pow_mul]
          _ = (-1) ^ 2 := by rw [hu4]
          _ = 1 := by simp
      have hneg1_ne1 : (-1 : ZMod r) ≠ 1 := by
        intro h
        have h20 : (2 : ZMod r) = 0 := by linear_combination -h
        have : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h20)
        exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp this)
      have hu4_ne1 : u ^ 4 ≠ 1 := by
        intro h; apply hneg1_ne1
        have := congrArg Units.val h
        rw [hu4] at this; simpa using this
      have hord : orderOf u = 8 := by
        have hdvd := orderOf_dvd_of_pow_eq_one hu8
        have hle : orderOf u ≤ 8 := Nat.le_of_dvd (by decide) hdvd
        have hne4 : ¬ orderOf u ∣ 4 := fun h => hu4_ne1 (orderOf_dvd_iff_pow_eq_one.mp h)
        have hpos : 0 < orderOf u := orderOf_pos u
        interval_cases h : orderOf u <;> simp_all
      have h8dvd : 8 ∣ r - 1 := by
        have hd := orderOf_dvd_card (x := u)
        rw [hord, ZMod.card_units_eq_totient, Nat.totient_prime hr] at hd
        exact hd
      have hrge : 2 ≤ r := hr.two_le
      omega
    have hnot7 : r % 8 ≠ 7 := by
      intro hr7
      have h2sq : IsSquare (2 : ZMod r) := (ZMod.exists_sq_eq_two_iff hr2).mpr (Or.inr hr7)
      obtain ⟨t, ht⟩ := h2sq
      have hneg1 : IsSquare (-1 : ZMod r) := by
        refine ⟨t ^ a, ?_⟩
        rw [← sq, ← pow_mul, mul_comm, pow_mul, sq, ← ht]; exact hz.symm
      have hne3 : r % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hneg1
      omega
    have hmod8 : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 := by omega
    have hmod3 : r % 8 = 3 → a % 2 = 1 := by
      intro hr3
      by_contra hae
      have hev : 2 ∣ a := by omega
      obtain ⟨k, hk⟩ := hev
      have hneg1 : IsSquare (-1 : ZMod r) := by
        refine ⟨(2 : ZMod r) ^ k, ?_⟩
        rw [← sq, ← pow_mul, mul_comm, ← hk]; exact hz.symm
      have hne3 : r % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hneg1
      omega
    have hmod5 : r % 8 = 5 → a % 4 = 2 := by
      intro hr5
      have hnot4 : ¬ 4 ∣ a := fun h => by have := h4div h; omega
      have hnot_odd : a % 2 ≠ 1 := by
        intro haodd
        have h2sq_neg : ¬ IsSquare (2 : ZMod r) := by
          rw [ZMod.exists_sq_eq_two_iff hr2]; omega
        have hneg1_sq : IsSquare (-1 : ZMod r) :=
          ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
        obtain ⟨i, hi_mul⟩ := hneg1_sq
        have hi : i ^ 2 = -1 := by rw [sq, ← hi_mul]
        set k := a / 2
        have hak : a = 2 * k + 1 := by omega
        have heq : (2 : ZMod r) * ((2 : ZMod r) ^ k) ^ 2 = i ^ 2 := by
          have h2a : (2 : ZMod r) * ((2 : ZMod r) ^ k) ^ 2 = (2 : ZMod r) ^ a := by
            conv_rhs => rw [hak, pow_succ, mul_comm 2 k, pow_mul]
            ring
          rw [h2a, hz, hi]
        have h2k_ne0 : (2 : ZMod r) ^ k ≠ 0 := by
          intro h0; rw [h0, zero_pow (by decide), mul_zero] at heq
          have : (-1 : ZMod r) = 0 := by rw [← hi, ← heq]
          norm_num at this
        apply h2sq_neg
        refine ⟨i * ((2 : ZMod r) ^ k)⁻¹, ?_⟩
        have hinv : ((2 : ZMod r) ^ k) * ((2 : ZMod r) ^ k)⁻¹ = 1 := mul_inv_cancel₀ h2k_ne0
        calc (2 : ZMod r) = (2 : ZMod r) * ((2 : ZMod r) ^ k * ((2 : ZMod r) ^ k)⁻¹) ^ 2 := by rw [hinv]; ring
          _ = ((2 : ZMod r) * ((2 : ZMod r) ^ k) ^ 2) * (((2 : ZMod r) ^ k)⁻¹) ^ 2 := by ring
          _ = i ^ 2 * (((2 : ZMod r) ^ k)⁻¹) ^ 2 := by rw [heq]
          _ = (i * ((2 : ZMod r) ^ k)⁻¹) * (i * ((2 : ZMod r) ^ k)⁻¹) := by ring
      omega
    exact ⟨hmod8, hmod3, hmod5, h4div⟩
  refine ⟨hpart1, ?_⟩
  intro n hn ha h4a hprod q hq hq2 hq8
  have hn0 : n ≠ 0 := hn.ne'
  have hnotq_2 : ¬ q ∣ 1 + 2 ^ n.factorization 2 :=
    fun hdiv => hq8 ((hpart1 (n.factorization 2) q ha hq hdiv).2.2.2 h4a)
  refine ⟨hnotq_2, ?_⟩
  have hprod_ne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by positivity
  have h2n_vq : (2 * n).factorization q = n.factorization q := by
    rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply]
    have h2q : (2 : ℕ).factorization q = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdiv
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdiv)
    omega
  have hall : n.factorization q =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q := by
    rw [← h2n_vq, ← hprod, Nat.factorization_prod hprod_ne, Finsupp.finset_sum_apply]
  rw [hall]
  have hzero2 : (1 + 2 ^ n.factorization 2).factorization q = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hnotq_2
  have hzeroq : (1 + q ^ n.factorization q).factorization q = 0 := by
    by_cases hqm : q ∈ n.primeFactors
    · have hqpos : 1 ≤ n.factorization q :=
        Nat.Prime.factorization_pos_of_dvd hq hn0 (Nat.dvd_of_mem_primeFactors hqm)
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdiv
      exact hq.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self q (by omega))).mp hdiv)
    · apply Nat.factorization_eq_zero_of_not_dvd
      have hv0 : n.factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun hd => hqm (Nat.mem_primeFactors.mpr ⟨hq, hd, hn0⟩))
      rw [hv0, pow_zero]
      intro hdiv
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdiv)
  have hs1 : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization q := by
    by_cases h2m : 2 ∈ n.primeFactors
    · rw [← Finset.add_sum_erase _ _ h2m, hzero2, zero_add]
    · rw [Finset.erase_eq_of_notMem h2m]
  have hs2 : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization q =
      ∑ p ∈ (n.primeFactors.erase 2).erase q, (1 + p ^ n.factorization p).factorization q := by
    by_cases hqm : q ∈ n.primeFactors.erase 2
    · rw [← Finset.add_sum_erase _ _ hqm, hzeroq, zero_add]
    · rw [Finset.erase_eq_of_notMem hqm]
  rw [hs1, hs2]
