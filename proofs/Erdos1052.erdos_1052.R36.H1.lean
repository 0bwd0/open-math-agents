import OMAReductions.R_Erdos1052_erdos_1052_R36

private lemma r36_telescope (M : ℕ) (hM : 2 ≤ M) :
    ∏ k ∈ Finset.Icc 3 M, ((k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1)) =
      (3 : ℝ) * (M : ℝ) / (2 * ((M : ℝ) + 1)) := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm2 : m = 1
    · subst hm2; simp; norm_num
    · have hm : 2 ≤ m := by omega
      have hIcc : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 3 m := by simp
      rw [hIcc, Finset.prod_insert hnot, ih hm]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by linarith
      have hm2' : ((m : ℝ) + 2) ≠ 0 := by linarith
      have hsq : ((m : ℝ) + 1) ^ 2 - 1 ≠ 0 := by nlinarith
      push_cast
      field_simp [hm_pos.ne', hm1, hm2', hsq]
      ring

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R36.H1 := by
  have hpart1 : ∀ p e : ℕ, p.Prime → 1 ≤ e → Even e →
      (p ≠ 2 → (1 + p ^ e).factorization 2 = 1) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + p ^ e → r % 4 = 1) := by
    intro p e hp he heven
    obtain ⟨k, hk⟩ := heven
    have he2 : e = 2 * k := by omega
    have hpow : p ^ e = (p ^ k) ^ 2 := by rw [he2, pow_mul]; ring
    constructor
    · intro hp2
      have hpodd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h2 | hodd
        · exact absurd h2 hp2
        · exact hodd
      have hpk_odd : (p ^ k) % 2 = 1 := by
        rw [Nat.pow_mod, hpodd, one_pow]; norm_num
      set q := p ^ k
      have hq4 : (q ^ 2) % 4 = 1 := by
        have : q = 2 * (q / 2) + 1 := by omega
        rw [this]; ring_nf; omega
      have h1pe_mod4 : (1 + p ^ e) % 4 = 2 := by rw [hpow]; omega
      set m := (1 + p ^ e) / 2
      have hm_eq : 1 + p ^ e = 2 * m := by omega
      have hm_odd : ¬ 2 ∣ m := by intro ⟨t, ht⟩; omega
      have hm0 : m ≠ 0 := by omega
      rw [hm_eq, Nat.factorization_mul (by decide) hm0, Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd hm_odd, add_zero]
    · intro r hr hr2 hrdvd
      haveI : Fact r.Prime := ⟨hr⟩
      have hsq : IsSquare (-1 : ZMod r) := by
        refine ⟨(p ^ k : ZMod r), ?_⟩
        have hz : ((1 + p ^ e : ℕ) : ZMod r) = 0 :=
          (ZMod.natCast_eq_zero_iff (1 + p ^ e) r).mpr hrdvd
        rw [hpow] at hz
        push_cast at hz
        rw [← sq]
        linear_combination -hz
      have hne3 : r % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
      have hrodd : r % 2 = 1 := by
        rcases hr.eq_two_or_odd with h2 | hodd
        · exact absurd h2 hr2
        · exact hodd
      omega
  refine ⟨hpart1, ?_⟩
  intro n hn ha hfac hprod
  have hn0 : n ≠ 0 := hn.ne'
  have hq_sum : ∀ q : ℕ, q.Prime → q % 4 = 3 →
      n.factorization q =
        ∑ p ∈ n.primeFactors.filter (fun p => p ≠ q ∧ Odd (n.factorization p)),
          (1 + p ^ n.factorization p).factorization q := by
    intro q hq hq4
    have hq2 : q ≠ 2 := by omega
    have hprod_ne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by positivity
    have h2n_vq : (2 * n).factorization q = n.factorization q := by
      rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply]
      have h2q : (2 : ℕ).factorization q = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hq2d
        have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2d
        exact hq2 this
      omega
    have hall : n.factorization q =
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q := by
      rw [← h2n_vq, ← hprod, Nat.factorization_prod hprod_ne, Finsupp.finset_sum_apply]
    rw [hall]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have he1 : 1 ≤ n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors hp)
    rw [Finset.mem_filter] at hnot
    push_neg at hnot
    by_cases hpq : p = q
    · subst hpq
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdiv
      have hppow : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
      exact hpp.not_dvd_one ((Nat.dvd_add_left hppow).mp hdiv)
    · have heven : Even (n.factorization p) := Nat.not_odd_iff_even.mp (hnot hp hpq)
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdiv
      have hmod1 := (hpart1 p (n.factorization p) hpp he1 heven).2 q hq hq2 hdiv
      omega
  have hodd_ex : ∃ p ∈ n.primeFactors, Odd (n.factorization p) := by
    by_contra hall
    push_neg at hall
    have heven_all : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have h1 : 1 ≤ n.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors hp)
      have hev : Even (n.factorization p) := Nat.not_odd_iff_even.mp (hall p hp)
      obtain ⟨k, hk⟩ := hev
      omega
    have h2mem : 2 ∈ n.primeFactors := by
      rw [Nat.mem_primeFactors]
      refine ⟨Nat.prime_two, ?_, hn0⟩
      exact (by simpa using Nat.pow_dvd_pow 2 ha : 2 ∣ 2 ^ n.factorization 2).trans (Nat.ordProj_dvd n 2)
    have hratio : ∏ p ∈ n.primeFactors, ((1 + (p : ℝ) ^ n.factorization p) / (p : ℝ) ^ n.factorization p) = 2 := by
      rw [Finset.prod_div_distrib]
      have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℝ) ^ n.factorization p)) = 2 * (n : ℝ) := by
        exact_mod_cast hprod
      have hden : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
        exact_mod_cast hfac
      rw [hnum, hden]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      field_simp [hn_pos.ne']
    set S := n.primeFactors.erase 2
    have hsplit : ((1 + (2 : ℝ) ^ n.factorization 2) / (2 : ℝ) ^ n.factorization 2) *
        ∏ p ∈ S, ((1 + (p : ℝ) ^ n.factorization p) / (p : ℝ) ^ n.factorization p) = 2 := by
      calc ((1 + (2 : ℝ) ^ n.factorization 2) / (2 : ℝ) ^ n.factorization 2) *
            ∏ p ∈ S, ((1 + (p : ℝ) ^ n.factorization p) / (p : ℝ) ^ n.factorization p)
          = ∏ p ∈ n.primeFactors, ((1 + (p : ℝ) ^ n.factorization p) / (p : ℝ) ^ n.factorization p) :=
            Finset.mul_prod_erase n.primeFactors
              (fun p => (1 + (p : ℝ) ^ n.factorization p) / (p : ℝ) ^ n.factorization p) h2mem
        _ = 2 := hratio
    have h2le : (1 + (2 : ℝ) ^ n.factorization 2) / (2 : ℝ) ^ n.factorization 2 ≤ 5 / 4 := by
      have ha2 : 2 ≤ n.factorization 2 := heven_all 2 h2mem
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ n.factorization 2 := by
        have : 2 ^ 2 ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by decide) ha2
        exact_mod_cast this
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n.factorization 2 := by linarith
      rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
      linarith
    set M := max 2 (S.sup id)
    have hM2 : 2 ≤ M := le_max_left _ _
    have hsub : S ⊆ Finset.Icc 3 M := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      have hpne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
      have hp3 : 3 ≤ p := by have := hpp.two_le; omega
      have hpM : p ≤ M := le_trans (Finset.le_sup (f := id) hp) (le_max_right _ _)
      exact Finset.mem_Icc.mpr ⟨hp3, hpM⟩
    have hS_le : ∏ p ∈ S, ((1 + (p : ℝ) ^ n.factorization p) / (p : ℝ) ^ n.factorization p) ≤
        ∏ k ∈ Finset.Icc 3 M, ((k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1)) := by
      calc ∏ p ∈ S, ((1 + (p : ℝ) ^ n.factorization p) / (p : ℝ) ^ n.factorization p)
          ≤ ∏ p ∈ S, ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) := by
            apply Finset.prod_le_prod
            · intro p _; positivity
            · intro p hp
              have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
              have hpne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
              have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := hpp.two_le; exact_mod_cast (by omega : 3 ≤ p)
              have he2 : 2 ≤ n.factorization p := heven_all p (Finset.mem_of_mem_erase hp)
              have hpe : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ n.factorization p := by
                have : p ^ 2 ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpp.pos he2
                exact_mod_cast this
              have hpos1 : (0 : ℝ) < (p : ℝ) ^ n.factorization p := by positivity
              have hpos2 : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
              rw [div_le_div_iff₀ hpos1 hpos2]
              nlinarith
        _ ≤ ∏ k ∈ Finset.Icc 3 M, ((k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1)) := by
            rw [← Finset.prod_sdiff hsub]
            have h1 : (1 : ℝ) ≤ ∏ k ∈ Finset.Icc 3 M \ S, ((k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1)) := by
              apply Finset.one_le_prod
              intro k hk
              have hk3 : (3 : ℝ) ≤ (k : ℝ) := by
                exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hk).1).1
              have hpos : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by nlinarith
              rw [one_le_div hpos]; linarith
            have h0 : (0 : ℝ) ≤ ∏ k ∈ S, ((k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1)) := by
              apply Finset.prod_nonneg
              intro k hk
              have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hsub hk)).1
              have hpos : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by nlinarith
              positivity
            exact le_mul_of_one_le_left h0 h1
    have htel : ∏ k ∈ Finset.Icc 3 M, ((k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1)) < 3 / 2 := by
      rw [r36_telescope M hM2]
      have hMp : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hS_lt : ∏ p ∈ S, ((1 + (p : ℝ) ^ n.factorization p) / (p : ℝ) ^ n.factorization p) < 3 / 2 :=
      lt_of_le_of_lt hS_le htel
    have h2pos : (0 : ℝ) ≤ (1 + (2 : ℝ) ^ n.factorization 2) / (2 : ℝ) ^ n.factorization 2 := by positivity
    have hSpos : (0 : ℝ) ≤ ∏ p ∈ S, ((1 + (p : ℝ) ^ n.factorization p) / (p : ℝ) ^ n.factorization p) :=
      Finset.prod_nonneg fun _ _ => by positivity
    nlinarith only [hsplit, h2le, hS_lt, h2pos, hSpos]
  have hnsq : ¬ IsSquare n := by
    rintro ⟨k, hk⟩
    obtain ⟨p, hp, hodd⟩ := hodd_ex
    have hk0 : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; exact hn0 hk
    have hvp : n.factorization p = 2 * k.factorization p := by
      rw [hk, Nat.factorization_mul hk0 hk0, Finsupp.add_apply]; ring
    obtain ⟨t, ht⟩ := hodd
    omega
  exact ⟨hq_sum, hodd_ex, hnsq⟩
