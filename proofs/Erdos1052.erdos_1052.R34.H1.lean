import OMAReductions.R_Erdos1052_erdos_1052_R34

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R34.H1 := by
  intro n hn ha hfac hprod
  have hn0 : n ≠ 0 := hn.ne'
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn0⟩
    exact (by simpa using Nat.pow_dvd_pow 2 ha : 2 ∣ 2 ^ n.factorization 2).trans (Nat.ordProj_dvd n 2)
  have hconj : 2 * (∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1)) < n := by
    have hmul_lt : (∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1)) *
        (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) <
        ∏ p ∈ n.primeFactors, (p ^ n.factorization p) ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_lt_prod_of_nonempty
      · intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have he1 := Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors hp)
        have hpe2 : 2 ≤ p ^ n.factorization p := by
          calc 2 ≤ p := hpp.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpp.pos he1
        exact Nat.mul_pos (by omega) (by positivity)
      · intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have he1 := Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors hp)
        have hpe1 : 1 ≤ p ^ n.factorization p := Nat.one_le_pow _ _ hpp.pos
        have hident : (p ^ n.factorization p - 1) * (1 + p ^ n.factorization p) + 1 =
            (p ^ n.factorization p) ^ 2 := by zify [hpe1]; ring
        omega
      · exact ⟨2, h2mem⟩
    rw [hprod, Finset.prod_pow, hfac, sq] at hmul_lt
    have hlt : n * (2 * ∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1)) < n * n := by linarith
    exact Nat.lt_of_mul_lt_mul_left hlt
  have htot_eq : n.totient = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p - 1) * (p - 1)) := by
    rw [Nat.totient_eq_prod_factorization hn0, Finsupp.prod, Nat.support_factorization]
  have htot_le : n.totient ≤ ∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1) := by
    rw [htot_eq]
    refine Finset.prod_le_prod' fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have he1 := Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hpow : p ^ (n.factorization p - 1) * p = p ^ n.factorization p := by
      rw [← pow_succ, Nat.sub_add_cancel he1]
    have h1 : 1 ≤ p ^ (n.factorization p - 1) := Nat.one_le_pow _ _ hpp.pos
    have h2 : 1 ≤ p := hpp.pos
    have hmul : p ^ (n.factorization p - 1) * (p - 1) + p ^ (n.factorization p - 1) =
        p ^ n.factorization p := by
      rw [← mul_add_one, Nat.sub_add_cancel h2, hpow]
    omega
  have h2tot : 2 * n.totient < n := by linarith
  refine ⟨hconj, htot_le, h2tot, ?_, ?_⟩
  · intro ha2
    set S := n.primeFactors.erase 2
    have htot_sp : (2 ^ (n.factorization 2 - 1) * (2 - 1)) *
        ∏ p ∈ S, (p ^ (n.factorization p - 1) * (p - 1)) = n.totient := by
      rw [htot_eq]; dsimp only [S]
      exact Finset.mul_prod_erase n.primeFactors (fun p => p ^ (n.factorization p - 1) * (p - 1)) h2mem
    have hconj_sp : (2 ^ n.factorization 2 - 1) * ∏ p ∈ S, (p ^ n.factorization p - 1) =
        ∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1) := by
      dsimp only [S]
      exact Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p - 1) h2mem
    have hS_le : ∏ p ∈ S, (p ^ (n.factorization p - 1) * (p - 1)) ≤
        ∏ p ∈ S, (p ^ n.factorization p - 1) := by
      refine Finset.prod_le_prod' fun p hp => ?_
      have hpm := Finset.mem_of_mem_erase hp
      have hpp := Nat.prime_of_mem_primeFactors hpm
      have he1 := Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors hpm)
      have hpow : p ^ (n.factorization p - 1) * p = p ^ n.factorization p := by
        rw [← pow_succ, Nat.sub_add_cancel he1]
      have h1 : 1 ≤ p ^ (n.factorization p - 1) := Nat.one_le_pow _ _ hpp.pos
      have h2 : 1 ≤ p := hpp.pos
      have hmul : p ^ (n.factorization p - 1) * (p - 1) + p ^ (n.factorization p - 1) =
          p ^ n.factorization p := by
        rw [← mul_add_one, Nat.sub_add_cancel h2, hpow]
      omega
    have h2_bound : 3 * (2 ^ (n.factorization 2 - 1) * (2 - 1)) ≤ 2 * (2 ^ n.factorization 2 - 1) := by
      set k := 2 ^ (n.factorization 2 - 1)
      have hk2 : 2 ≤ k := by
        have : 2 ^ 1 ≤ 2 ^ (n.factorization 2 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa [k] using this
      have h2k : 2 ^ n.factorization 2 = 2 * k := by
        have : n.factorization 2 = (n.factorization 2 - 1) + 1 := by omega
        rw [this, pow_succ]; dsimp only [k]; ring
      rw [h2k]; omega
    have h3le : 3 * n.totient ≤ 2 * ∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1) := by
      rw [← htot_sp, ← hconj_sp]
      calc 3 * ((2 ^ (n.factorization 2 - 1) * (2 - 1)) * ∏ p ∈ S, (p ^ (n.factorization p - 1) * (p - 1)))
          = (3 * (2 ^ (n.factorization 2 - 1) * (2 - 1))) * ∏ p ∈ S, (p ^ (n.factorization p - 1) * (p - 1)) := by ring
        _ ≤ (2 * (2 ^ n.factorization 2 - 1)) * ∏ p ∈ S, (p ^ n.factorization p - 1) :=
            Nat.mul_le_mul h2_bound hS_le
        _ = 2 * ((2 ^ n.factorization 2 - 1) * ∏ p ∈ S, (p ^ n.factorization p - 1)) := by ring
    omega
  · intro ha4
    set S := n.primeFactors.erase 2
    have htot_sp : (2 ^ (n.factorization 2 - 1) * (2 - 1)) *
        ∏ p ∈ S, (p ^ (n.factorization p - 1) * (p - 1)) = n.totient := by
      rw [htot_eq]; dsimp only [S]
      exact Finset.mul_prod_erase n.primeFactors (fun p => p ^ (n.factorization p - 1) * (p - 1)) h2mem
    have hconj_sp : (2 ^ n.factorization 2 - 1) * ∏ p ∈ S, (p ^ n.factorization p - 1) =
        ∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1) := by
      dsimp only [S]
      exact Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p - 1) h2mem
    have hS_le : ∏ p ∈ S, (p ^ (n.factorization p - 1) * (p - 1)) ≤
        ∏ p ∈ S, (p ^ n.factorization p - 1) := by
      refine Finset.prod_le_prod' fun p hp => ?_
      have hpm := Finset.mem_of_mem_erase hp
      have hpp := Nat.prime_of_mem_primeFactors hpm
      have he1 := Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors hpm)
      have hpow : p ^ (n.factorization p - 1) * p = p ^ n.factorization p := by
        rw [← pow_succ, Nat.sub_add_cancel he1]
      have h1 : 1 ≤ p ^ (n.factorization p - 1) := Nat.one_le_pow _ _ hpp.pos
      have h2 : 1 ≤ p := hpp.pos
      have hmul : p ^ (n.factorization p - 1) * (p - 1) + p ^ (n.factorization p - 1) =
          p ^ n.factorization p := by
        rw [← mul_add_one, Nat.sub_add_cancel h2, hpow]
      omega
    have h2_bound : 15 * (2 ^ (n.factorization 2 - 1) * (2 - 1)) ≤ 8 * (2 ^ n.factorization 2 - 1) := by
      set k := 2 ^ (n.factorization 2 - 1)
      have hk8 : 8 ≤ k := by
        have : 2 ^ 3 ≤ 2 ^ (n.factorization 2 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa [k] using this
      have h2k : 2 ^ n.factorization 2 = 2 * k := by
        have : n.factorization 2 = (n.factorization 2 - 1) + 1 := by omega
        rw [this, pow_succ]; dsimp only [k]; ring
      rw [h2k]; omega
    have h15le : 15 * n.totient ≤ 8 * ∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1) := by
      rw [← htot_sp, ← hconj_sp]
      calc 15 * ((2 ^ (n.factorization 2 - 1) * (2 - 1)) * ∏ p ∈ S, (p ^ (n.factorization p - 1) * (p - 1)))
          = (15 * (2 ^ (n.factorization 2 - 1) * (2 - 1))) * ∏ p ∈ S, (p ^ (n.factorization p - 1) * (p - 1)) := by ring
        _ ≤ (8 * (2 ^ n.factorization 2 - 1)) * ∏ p ∈ S, (p ^ n.factorization p - 1) :=
            Nat.mul_le_mul h2_bound hS_le
        _ = 8 * ((2 ^ n.factorization 2 - 1) * ∏ p ∈ S, (p ^ n.factorization p - 1)) := by ring
    omega
