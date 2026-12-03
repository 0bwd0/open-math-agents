import OMAReductions.R_Erdos1052_erdos_1052_R38

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R38.H1 := by
  intro n hn h4 hfac hprod
  have hn0 : n ≠ 0 := hn.ne'
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn0⟩
    have h21 : 2 ^ 1 ∣ 2 ^ n.factorization 2 := Nat.pow_dvd_pow 2 (by omega)
    exact (by simpa using h21 : 2 ∣ 2 ^ n.factorization 2).trans (Nat.ordProj_dvd n 2)
  have h1 : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + p ^ (n.factorization p - 1))) *
        (∏ p ∈ n.primeFactors, p) = n * (∏ p ∈ n.primeFactors, (p + 1)) := by
    calc (∏ p ∈ n.primeFactors, (p ^ n.factorization p + p ^ (n.factorization p - 1))) *
          (∏ p ∈ n.primeFactors, p)
        = ∏ p ∈ n.primeFactors, ((p ^ n.factorization p + p ^ (n.factorization p - 1)) * p) :=
          (Finset.prod_mul_distrib).symm
      _ = ∏ p ∈ n.primeFactors, (p ^ n.factorization p * (p + 1)) := by
          refine Finset.prod_congr rfl fun p hp => ?_
          have he : 1 ≤ n.factorization p := by
            have hne : n.factorization p ≠ 0 := by
              have := (Nat.mem_primeFactors.mp hp)
              exact Nat.Prime.factorization_pos_of_dvd this.1 hn0 this.2.1 |>.ne'
            omega
          have hpow : p ^ (n.factorization p - 1) * p = p ^ n.factorization p := by
            rw [← pow_succ, Nat.sub_add_cancel he]
          calc (p ^ n.factorization p + p ^ (n.factorization p - 1)) * p
              = p ^ n.factorization p * p + p ^ (n.factorization p - 1) * p := by ring
            _ = p ^ n.factorization p * p + p ^ n.factorization p := by rw [hpow]
            _ = p ^ n.factorization p * (p + 1) := by ring
      _ = (∏ p ∈ n.primeFactors, p ^ n.factorization p) * (∏ p ∈ n.primeFactors, (p + 1)) :=
          Finset.prod_mul_distrib
      _ = n * (∏ p ∈ n.primeFactors, (p + 1)) := by rw [hfac]
  set S := n.primeFactors.erase 2
  have h2 : 48 * n ≤
      17 * (∏ p ∈ n.primeFactors, (p ^ n.factorization p + p ^ (n.factorization p - 1))) := by
    have hsplit1 : (1 + 2 ^ n.factorization 2) * ∏ p ∈ S, (1 + p ^ n.factorization p) = 2 * n := by
      rw [← hprod]
      exact Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem
    have hsplit2 : (2 ^ n.factorization 2 + 2 ^ (n.factorization 2 - 1)) *
        ∏ p ∈ S, (p ^ n.factorization p + p ^ (n.factorization p - 1)) =
        ∏ p ∈ n.primeFactors, (p ^ n.factorization p + p ^ (n.factorization p - 1)) :=
      Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p + p ^ (n.factorization p - 1)) h2mem
    have h2_bound : 24 * (1 + 2 ^ n.factorization 2) ≤
        17 * (2 ^ n.factorization 2 + 2 ^ (n.factorization 2 - 1)) := by
      set k := 2 ^ (n.factorization 2 - 1)
      have hk8 : 8 ≤ k := by
        have : 2 ^ 3 ≤ 2 ^ (n.factorization 2 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa [k] using this
      have h2k : 2 ^ n.factorization 2 = 2 * k := by
        have : n.factorization 2 = (n.factorization 2 - 1) + 1 := by omega
        rw [this, pow_succ]; dsimp only [k]; ring
      rw [h2k]; omega
    have hS_bound : ∏ p ∈ S, (1 + p ^ n.factorization p) ≤
        ∏ p ∈ S, (p ^ n.factorization p + p ^ (n.factorization p - 1)) := by
      refine Finset.prod_le_prod' fun p hp => ?_
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      have hpos : 1 ≤ p ^ (n.factorization p - 1) := Nat.one_le_pow _ _ hpp.pos
      omega
    have hmul := Nat.mul_le_mul h2_bound hS_bound
    calc 48 * n = 24 * (2 * n) := by ring
      _ = 24 * ((1 + 2 ^ n.factorization 2) * ∏ p ∈ S, (1 + p ^ n.factorization p)) := by rw [← hsplit1]
      _ = (24 * (1 + 2 ^ n.factorization 2)) * ∏ p ∈ S, (1 + p ^ n.factorization p) := by ring
      _ ≤ (17 * (2 ^ n.factorization 2 + 2 ^ (n.factorization 2 - 1))) *
            ∏ p ∈ S, (p ^ n.factorization p + p ^ (n.factorization p - 1)) := hmul
      _ = 17 * ((2 ^ n.factorization 2 + 2 ^ (n.factorization 2 - 1)) *
            ∏ p ∈ S, (p ^ n.factorization p + p ^ (n.factorization p - 1))) := by ring
      _ = 17 * ∏ p ∈ n.primeFactors, (p ^ n.factorization p + p ^ (n.factorization p - 1)) := by rw [hsplit2]
  have h3 : 32 * (∏ p ∈ S, p) ≤ 17 * (∏ p ∈ S, (p + 1)) := by
    have hmul := Nat.mul_le_mul_right (∏ p ∈ n.primeFactors, p) h2
    have hrhs : 17 * (∏ p ∈ n.primeFactors, (p ^ n.factorization p + p ^ (n.factorization p - 1))) *
        (∏ p ∈ n.primeFactors, p) = 17 * n * (∏ p ∈ n.primeFactors, (p + 1)) := by
      calc _ = 17 * ((∏ p ∈ n.primeFactors, (p ^ n.factorization p + p ^ (n.factorization p - 1))) *
              (∏ p ∈ n.primeFactors, p)) := by ring
        _ = 17 * (n * ∏ p ∈ n.primeFactors, (p + 1)) := by rw [h1]
        _ = 17 * n * ∏ p ∈ n.primeFactors, (p + 1) := by ring
    rw [hrhs] at hmul
    have hsP : 2 * ∏ p ∈ S, p = ∏ p ∈ n.primeFactors, p :=
      Finset.mul_prod_erase n.primeFactors (fun p => p) h2mem
    have hsP1 : 3 * ∏ p ∈ S, (p + 1) = ∏ p ∈ n.primeFactors, (p + 1) :=
      Finset.mul_prod_erase n.primeFactors (fun p => p + 1) h2mem
    rw [← hsP, ← hsP1] at hmul
    have h3n : (3 * n) * (32 * ∏ p ∈ S, p) ≤ (3 * n) * (17 * ∏ p ∈ S, (p + 1)) := by
      calc (3 * n) * (32 * ∏ p ∈ S, p) = 48 * n * (2 * ∏ p ∈ S, p) := by ring
        _ ≤ 17 * n * (3 * ∏ p ∈ S, (p + 1)) := hmul
        _ = (3 * n) * (17 * ∏ p ∈ S, (p + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left h3n (by omega)
  have h4_card : 5 ≤ n.primeFactors.card := by
    have hScard_rel : S.card + 1 = n.primeFactors.card := by
      have := Finset.card_erase_add_one h2mem
      exact this
    suffices hS4 : 4 ≤ S.card by omega
    by_contra hlt
    push_neg at hlt
    have hodd_p : ∀ p ∈ S, p.Prime ∧ 3 ≤ p := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      have hne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
      have h2le := hpp.two_le
      exact ⟨hpp, by omega⟩
    have hcard_cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
    rcases hcard_cases with hc0 | hc1 | hc2 | hc3
    · rw [Finset.card_eq_zero.mp hc0] at h3
      simp at h3
    · obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hc1
      have hp0_ge : 3 ≤ p₀ := (hodd_p p₀ (by rw [hp₀]; simp)).2
      rw [hp₀] at h3
      simp at h3
      omega
    · let emb : Fin 2 ↪o ℕ := S.orderEmbOfFin hc2
      set p₀ := emb 0
      set p₁ := emb 1
      have hp0_m : p₀ ∈ S := Finset.orderEmbOfFin_mem S hc2 0
      have hp1_m : p₁ ∈ S := Finset.orderEmbOfFin_mem S hc2 1
      have h01 : p₀ < p₁ := emb.strictMono (by decide : (0 : Fin 2) < 1)
      have hp0_ge : 3 ≤ p₀ := (hodd_p p₀ hp0_m).2
      have hp1_p : p₁.Prime := (hodd_p p₁ hp1_m).1
      have hp1_ge : 5 ≤ p₁ := by
        by_contra hle; have : p₁ = 4 := by omega
        rw [this] at hp1_p; exact absurd hp1_p (by decide)
      have hSeq : S = {p₀, p₁} := by
        ext x; constructor
        · intro hx
          have : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hx
          obtain ⟨i, rfl⟩ := this; fin_cases i <;> simp [p₀, p₁]
        · intro hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hp0_m
          · rw [Finset.mem_singleton.mp hx]; exact hp1_m
      rw [hSeq, Finset.prod_pair h01.ne, Finset.prod_pair h01.ne] at h3
      have b0 : 3 * (p₀ + 1) ≤ 4 * p₀ := by omega
      have b1 : 5 * (p₁ + 1) ≤ 6 * p₁ := by omega
      have hmul1 : 15 * ((p₀ + 1) * (p₁ + 1)) ≤ 24 * (p₀ * p₁) := by
        calc 15 * ((p₀ + 1) * (p₁ + 1)) = (3 * (p₀ + 1)) * (5 * (p₁ + 1)) := by ring
          _ ≤ (4 * p₀) * (6 * p₁) := Nat.mul_le_mul b0 b1
          _ = 24 * (p₀ * p₁) := by ring
      have hpos : 0 < p₀ * p₁ := Nat.mul_pos (by omega) (by omega)
      nlinarith only [h3, hmul1, hpos]
    · let emb : Fin 3 ↪o ℕ := S.orderEmbOfFin hc3
      set p₀ := emb 0
      set p₁ := emb 1
      set p₂ := emb 2
      have hp0_m : p₀ ∈ S := Finset.orderEmbOfFin_mem S hc3 0
      have hp1_m : p₁ ∈ S := Finset.orderEmbOfFin_mem S hc3 1
      have hp2_m : p₂ ∈ S := Finset.orderEmbOfFin_mem S hc3 2
      have h01 : p₀ < p₁ := emb.strictMono (by decide : (0 : Fin 3) < 1)
      have h12 : p₁ < p₂ := emb.strictMono (by decide : (1 : Fin 3) < 2)
      have h02 : p₀ < p₂ := h01.trans h12
      have hp0_ge : 3 ≤ p₀ := (hodd_p p₀ hp0_m).2
      have hp1_p : p₁.Prime := (hodd_p p₁ hp1_m).1
      have hp2_p : p₂.Prime := (hodd_p p₂ hp2_m).1
      have hp1_ge : 5 ≤ p₁ := by
        by_contra hle; have : p₁ = 4 := by omega
        rw [this] at hp1_p; exact absurd hp1_p (by decide)
      have hp2_ge : 7 ≤ p₂ := by
        by_contra hle; have : p₂ = 6 := by omega
        rw [this] at hp2_p; exact absurd hp2_p (by decide)
      have hSeq : S = {p₀, p₁, p₂} := by
        ext x; constructor
        · intro hx
          have : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hx
          obtain ⟨i, rfl⟩ := this; fin_cases i <;> simp [p₀, p₁, p₂]
        · intro hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hp0_m
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hp1_m
            · rw [Finset.mem_singleton.mp hx]; exact hp2_m
      have hp_prod : ∏ p ∈ S, p = p₀ * (p₁ * p₂) := by
        rw [hSeq, Finset.prod_insert (by simp [h01.ne, h02.ne]), Finset.prod_pair h12.ne]
      have hp1_prod : ∏ p ∈ S, (p + 1) = (p₀ + 1) * ((p₁ + 1) * (p₂ + 1)) := by
        rw [hSeq, Finset.prod_insert (by simp [h01.ne, h02.ne]), Finset.prod_pair h12.ne]
      rw [hp_prod, hp1_prod] at h3
      have b0 : 3 * (p₀ + 1) ≤ 4 * p₀ := by omega
      have b1 : 5 * (p₁ + 1) ≤ 6 * p₁ := by omega
      have b2 : 7 * (p₂ + 1) ≤ 8 * p₂ := by omega
      have hmul1 : 105 * ((p₀ + 1) * ((p₁ + 1) * (p₂ + 1))) ≤ 192 * (p₀ * (p₁ * p₂)) := by
        calc 105 * ((p₀ + 1) * ((p₁ + 1) * (p₂ + 1)))
            = (3 * (p₀ + 1)) * ((5 * (p₁ + 1)) * (7 * (p₂ + 1))) := by ring
          _ ≤ (4 * p₀) * ((6 * p₁) * (8 * p₂)) :=
              Nat.mul_le_mul b0 (Nat.mul_le_mul b1 b2)
          _ = 192 * (p₀ * (p₁ * p₂)) := by ring
      have hpos : 0 < p₀ * (p₁ * p₂) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
      nlinarith only [h3, hmul1, hpos]
  exact ⟨h1, h2, h3, h4_card⟩
