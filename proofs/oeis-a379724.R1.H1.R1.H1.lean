import OMAReductions.R_oeis_a379724_R1_H1_R1

-- Step oeis-a379724.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a379724.R1.H1.R1
-- Credit: @sonyafarmer54-art
-- H1 := ∀ k : ℕ, 2 ≤ k → k.primeFactors.card ≤ 2 → OMA.S_oeis_a379724.sigma k = 2 * k - 1 → ∃ q : ℕ, k = 2 ^ q

/-- Geometric sum with ratio `m + 1`, without subtraction. -/
theorem OMA.a379724_geo (m n : ℕ) :
    m * ∑ i ∈ Finset.range n, (m + 1) ^ i + 1 = (m + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    linarith

/-- `(p - 1) σ(p ^ a) + 1 = p ^ (a + 1)`. -/
theorem OMA.a379724_sigma_pp (p a : ℕ) (hp : p.Prime) :
    (p - 1) * (∑ d ∈ (p ^ a).divisors, d) + 1 = p * p ^ a := by
  rw [Nat.sum_divisors_prime_pow hp]
  have h := OMA.a379724_geo (p - 1) (a + 1)
  rw [Nat.sub_add_cancel hp.one_le] at h
  rw [h, pow_succ, mul_comm]

/-- Prime power case: `(p - 2) (X - 1) = 0`. -/
theorem OMA.a379724_pp (p X S : ℕ) (hp : 2 ≤ p) (hX : 2 ≤ X)
    (h1 : (p - 1) * S + 1 = p * X) (h2 : S + 1 = 2 * X) : p = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h1
  have h1' : (m : ℤ) * S + 1 = (m + 1) * X := by exact_mod_cast h1
  have h2' : (S : ℤ) + 1 = 2 * X := by exact_mod_cast h2
  have key : ((m : ℤ) - 1) * ((X : ℤ) - 1) = 0 := by
    linear_combination h1' - (m : ℤ) * h2'
  have hX' : (X : ℤ) - 1 ≠ 0 := by
    have : (2 : ℤ) ≤ X := by exact_mod_cast hX
    omega
  have hm : (m : ℤ) - 1 = 0 := by
    rcases mul_eq_zero.1 key with h | h
    · exact h
    · exact absurd h hX'
  omega

/-- One prime is `2`: the other prime equals `2 X`. -/
theorem OMA.a379724_two (q X Y S T : ℕ) (hq : 2 ≤ q) (hY : 2 ≤ Y)
    (h1 : S + 1 = 2 * X) (h3 : (q - 1) * T + 1 = q * Y)
    (h2 : S * T + 1 = 2 * (X * Y)) : q = 2 * X := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h3
  have h1' : (S : ℤ) + 1 = 2 * X := by exact_mod_cast h1
  have h3' : (m : ℤ) * T + 1 = (m + 1) * Y := by exact_mod_cast h3
  have h2' : (S : ℤ) * T + 1 = 2 * (X * Y) := by exact_mod_cast h2
  have key : (2 * (X : ℤ) - (m + 1)) * ((T : ℤ) - Y) = 0 := by
    linear_combination h2' - (T : ℤ) * h1' - h3'
  have hD : (m : ℤ) * ((T : ℤ) - Y) = Y - 1 := by linear_combination h3'
  have hne : (T : ℤ) - Y ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hD
    have : (2 : ℤ) ≤ Y := by exact_mod_cast hY
    omega
  rcases mul_eq_zero.1 key with h | h
  · omega
  · exact absurd h hne

/-- Two odd primes: `σ` is too small. -/
theorem OMA.a379724_odd (p q X Y S T : ℕ) (hp : 3 ≤ p) (hq : 5 ≤ q) (hX : 3 ≤ X)
    (hY : 5 ≤ Y) (h1 : (p - 1) * S + 1 = p * X) (h3 : (q - 1) * T + 1 = q * Y)
    (h2 : S * T + 1 = 2 * (X * Y)) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 3 := ⟨p - 3, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 5 := ⟨q - 5, by omega⟩
  have e1 : m + 3 - 1 = m + 2 := by omega
  have e3 : n + 5 - 1 = n + 4 := by omega
  rw [e1] at h1
  rw [e3] at h3
  have hS : 2 * S + 1 ≤ 3 * X := by
    by_contra hc
    have hc' : 3 * X ≤ 2 * S := by omega
    have h := Nat.mul_le_mul_left (m + 2) hc'
    nlinarith [h, h1, Nat.zero_le (m * X)]
  have hT : 4 * T + 1 ≤ 5 * Y := by
    by_contra hc
    have hc' : 5 * Y ≤ 4 * T := by omega
    have h := Nat.mul_le_mul_left (n + 4) hc'
    nlinarith [h, h3, Nat.zero_le (n * Y)]
  have hST := Nat.mul_le_mul hS hT
  have hXY := Nat.mul_le_mul hX hY
  nlinarith [hST, hXY, h2, Nat.zero_le S, Nat.zero_le T]

/-- A number with at most two prime factors is `p ^ a` or `p ^ a * q ^ b`. -/
theorem OMA.a379724_decomp (k : ℕ) (hk : 2 ≤ k) (hc : k.primeFactors.card ≤ 2) :
    (∃ p a : ℕ, p.Prime ∧ 1 ≤ a ∧ k = p ^ a) ∨
    (∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 ≤ a ∧ 1 ≤ b ∧ k = p ^ a * q ^ b) := by
  have hk0 : k ≠ 0 := by omega
  have hprod : ∏ r ∈ k.primeFactors, r ^ k.factorization r = k := by
    have h := Nat.prod_factorization_pow_eq_self hk0
    rwa [Finsupp.prod, Nat.support_factorization] at h
  have hmem : ∀ r ∈ k.primeFactors, r.Prime ∧ 1 ≤ k.factorization r := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have := hrp.factorization_pos_of_dvd hk0 (Nat.dvd_of_mem_primeFactors hr)
    exact ⟨hrp, by omega⟩
  have h012 : k.primeFactors.card = 0 ∨ k.primeFactors.card = 1 ∨
      k.primeFactors.card = 2 := by omega
  rcases h012 with h | h | h
  · rw [Finset.card_eq_zero] at h
    rw [h, Finset.prod_empty] at hprod
    omega
  · obtain ⟨p, hs⟩ := Finset.card_eq_one.1 h
    have hp := hmem p (by rw [hs]; exact Finset.mem_singleton_self p)
    rw [hs, Finset.prod_singleton] at hprod
    exact Or.inl ⟨p, _, hp.1, hp.2, hprod.symm⟩
  · obtain ⟨p, q, hne, hs⟩ := Finset.card_eq_two.1 h
    have hp := hmem p (by rw [hs]; simp)
    have hq := hmem q (by rw [hs]; simp)
    rw [hs, Finset.prod_pair hne] at hprod
    exact Or.inr ⟨p, q, _, _, hp.1, hq.1, hne, hp.2, hq.2, hprod.symm⟩

/-- `σ(k) = 2 k - 1` with at most two prime factors forces a power of two:
prime powers give `(p - 2) (p ^ a - 1) = 0`, `2 ^ a q ^ b` forces `q = 2 ^ (a + 1)`,
and two odd primes give `σ(k) < 2 k - 1`. -/
theorem OMA.solution : OMA.R_oeis_a379724_R1_H1_R1.H1 := by
  intro k hk hc hs
  unfold OMA.S_oeis_a379724.sigma at hs
  rcases OMA.a379724_decomp k hk hc with
    ⟨p, a, hp, ha, rfl⟩ | ⟨p, q, a, b, hp, hq, hne, ha, hb, rfl⟩
  · have h1 := OMA.a379724_sigma_pp p a hp
    have h2 : (∑ d ∈ (p ^ a).divisors, d) + 1 = 2 * p ^ a := by omega
    have h := OMA.a379724_pp p (p ^ a) _ hp.two_le hk h1 h2
    exact ⟨a, by rw [h]⟩
  · have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
      Nat.Coprime.pow a b ((Nat.coprime_primes hp hq).2 hne)
    rw [hcop.sum_divisors_mul] at hs
    have h1 := OMA.a379724_sigma_pp p a hp
    have h3 := OMA.a379724_sigma_pp q b hq
    have hX : p ≤ p ^ a := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
    have hY : q ≤ q ^ b := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ b := Nat.pow_le_pow_right hq.pos hb
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have h2 : (∑ d ∈ (p ^ a).divisors, d) * (∑ d ∈ (q ^ b).divisors, d) + 1 =
        2 * (p ^ a * q ^ b) := by omega
    have h2' : (∑ d ∈ (q ^ b).divisors, d) * (∑ d ∈ (p ^ a).divisors, d) + 1 =
        2 * (q ^ b * p ^ a) := by
      rw [mul_comm, mul_comm (q ^ b)]; exact h2
    by_cases hp2' : p = 2
    · subst hp2'
      rw [show (2 - 1 : ℕ) = 1 from rfl, one_mul] at h1
      have h := OMA.a379724_two q (2 ^ a) (q ^ b) _ _ hq2 (by omega) h1 h3 h2
      exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 ⟨2 ^ a, h⟩) hne
    by_cases hq2' : q = 2
    · subst hq2'
      rw [show (2 - 1 : ℕ) = 1 from rfl, one_mul] at h3
      have h := OMA.a379724_two p (2 ^ b) (p ^ a) _ _ hp2 (by omega) h3 h1 h2'
      exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 ⟨2 ^ b, h⟩) (Ne.symm hne)
    have hp3 : 3 ≤ p := by omega
    have hq3 : 3 ≤ q := by omega
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hq4 : q ≠ 4 := by
        rintro rfl
        exact absurd hq (by norm_num)
      exact (OMA.a379724_odd p q (p ^ a) (q ^ b) _ _ hp3 (by omega) (by omega) (by omega)
        h1 h3 h2).elim
    · have hp4 : p ≠ 4 := by
        rintro rfl
        exact absurd hp (by norm_num)
      exact (OMA.a379724_odd q p (q ^ b) (p ^ a) _ _ hq3 (by omega) (by omega) (by omega)
        h3 h1 h2').elim
