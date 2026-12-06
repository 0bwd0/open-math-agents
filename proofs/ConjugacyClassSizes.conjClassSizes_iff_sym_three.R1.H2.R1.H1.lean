import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1

/-!
# Centerless even-order groups have an odd prime divisor, order ≥ 6, are non-abelian, and invert elements

Proves `H1` of `ConjugacyClassSizes.conjClassSizes_iff_sym_three.R1.H2.R1`.
-/

open ConjugacyClassSizes

private lemma eq_two_pow_of_prime_dvd (n : ℕ) (hn : 0 < n) (h : ∀ p : ℕ, p.Prime → p ∣ n → p = 2) :
    ∃ k : ℕ, n = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, by simp [h1]⟩
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
      have hp2 : p = 2 := h p hp hpd
      subst hp2
      obtain ⟨m, rfl⟩ := hpd
      have hm_pos : 0 < m := by omega
      have hm_lt : m < 2 * m := by omega
      have hm_dvd : ∀ q : ℕ, q.Prime → q ∣ m → q = 2 :=
        fun q hq hqm => h q hq (hqm.trans (dvd_mul_left m 2))
      obtain ⟨k, hk⟩ := ih m hm_lt hm_pos hm_dvd
      exact ⟨k + 1, by rw [hk, pow_succ']⟩

theorem OMA.solution : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1.H1 := by
  intro hmain G _ _ _ h hrat hcenter heven
  have hm_pos : 0 < Nat.card G := Nat.card_pos
  have hodd_prime : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Nat.card G := by
    by_contra hno
    push Not at hno
    have h2grp : IsPGroup 2 G := by
      rw [IsPGroup.iff_card]
      exact eq_two_pow_of_prime_dvd (Nat.card G) hm_pos fun p hp hpd => by
        by_contra hp2
        exact hno p hp (hp.odd_of_ne_two hp2) hpd
    have hcent_nt : Nontrivial (Subgroup.center G) := h2grp.center_nontrivial
    obtain ⟨⟨z, hz⟩, hzne⟩ := exists_ne (1 : Subgroup.center G)
    rw [hcenter] at hz
    exact hzne (Subtype.ext hz)
  obtain ⟨p, hp_prime, hp_odd, hp_dvd⟩ := hodd_prime
  have h2_dvd : 2 ∣ Nat.card G := even_iff_two_dvd.mp heven
  have hcop2p : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h2p => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp h2p
    subst this
    exact (Nat.not_odd_iff_even.mpr even_two) hp_odd)
  have h2p_dvd : 2 * p ∣ Nat.card G := hcop2p.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    have hp2 : p ≠ 2 := fun h2 => by subst h2; exact (Nat.not_odd_iff_even.mpr even_two) hp_odd
    omega
  have hge6 : 6 ≤ Nat.card G := by
    calc 6 ≤ 2 * p := by omega
      _ ≤ Nat.card G := Nat.le_of_dvd hm_pos h2p_dvd
  have hnonab : ∃ g h : G, g * h ≠ h * g := by
    by_contra hab
    push Not at hab
    obtain ⟨x, hx1⟩ := exists_ne (1 : G)
    have hmem : x ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr (fun g => hab g x)
    rw [hcenter] at hmem
    exact hx1 hmem
  have hinv : ∀ x : G, IsConj x x⁻¹ := by
    intro x
    have hcop : (Nat.card G).Coprime (Nat.card G - 1) := by
      have : (Nat.card G - 1).Coprime (Nat.card G) := by
        rw [show Nat.card G = (Nat.card G - 1) + 1 by omega]
        exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
      exact this.symm
    have hpow := hrat x (Nat.card G - 1) hcop
    have hmul : x ^ (Nat.card G - 1) * x = 1 := by
      rw [← pow_succ, show (Nat.card G - 1) + 1 = Nat.card G by omega,
        Nat.card_eq_fintype_card, pow_card_eq_one]
    have heq : x ^ (Nat.card G - 1) = x⁻¹ := eq_inv_of_mul_eq_one_left hmul
    rwa [heq] at hpow
  exact hmain G h hrat hcenter heven hge6 ⟨p, hp_prime, hp_odd, hp_dvd⟩ hnonab hinv
