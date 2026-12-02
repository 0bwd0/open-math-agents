import OMAStatements.S_arxiv_2608_15219

namespace OMA.S_arxiv_2608_15219

private lemma qPoch_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : qPoch q n ≠ 0 := by
  unfold qPoch
  rw [Finset.prod_ne_zero_iff]
  intro j _ h
  have h1 : q ^ (j + 1) = 1 := (sub_eq_zero.mp h).symm
  have hnorm : ‖q ^ (j + 1)‖ = 1 := by rw [h1, norm_one]
  rw [norm_pow] at hnorm
  have hlt : ‖q‖ ^ (j + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero j)
  linarith

private lemma qPoch_succ (q : ℂ) (n : ℕ) :
    qPoch q (n + 1) = qPoch q n * (1 - q ^ (n + 1)) := by
  unfold qPoch
  rw [Finset.prod_range_succ]

private lemma qbinom_zero_right {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) : qbinom q N 0 = 1 := by
  unfold qbinom
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, qPoch, Finset.range_zero, Finset.prod_empty,
    one_mul]
  exact div_self (qPoch_ne_zero hq N)

private lemma qbinom_self {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) : qbinom q N N = 1 := by
  unfold qbinom
  simp only [le_refl, ↓reduceIte, Nat.sub_self, qPoch, Finset.range_zero, Finset.prod_empty,
    mul_one]
  exact div_self (qPoch_ne_zero hq N)

private lemma qbinom_of_gt (q : ℂ) {N k : ℕ} (h : N < k) : qbinom q N k = 0 := by
  unfold qbinom
  simp [Nat.not_le.mpr h]

private lemma qbinom_pascal {q : ℂ} (hq : ‖q‖ < 1) (N k : ℕ) :
    qbinom q (N + 1) (k + 1) = q ^ (k + 1) * qbinom q N (k + 1) + qbinom q N k := by
  by_cases h1 : k + 1 ≤ N
  · have hkN : k ≤ N := by omega
    have hsub : N + 1 - (k + 1) = N - k := by omega
    have hsub2 : N - k = (N - (k + 1)) + 1 := by omega
    unfold qbinom
    simp only [show k + 1 ≤ N + 1 by omega, h1, hkN, ↓reduceIte, hsub]
    have hpN : qPoch q (N + 1) = qPoch q N * (1 - q ^ (N + 1)) := qPoch_succ q N
    have hpk : qPoch q (k + 1) = qPoch q k * (1 - q ^ (k + 1)) := qPoch_succ q k
    have hpd : qPoch q (N - k) = qPoch q (N - (k + 1)) * (1 - q ^ (N - k)) := by
      conv_lhs => rw [hsub2, qPoch_succ, ← hsub2]
    have hne1 : qPoch q k ≠ 0 := qPoch_ne_zero hq k
    have hne2 : qPoch q (N - (k + 1)) ≠ 0 := qPoch_ne_zero hq (N - (k + 1))
    have hne3 : 1 - q ^ (k + 1) ≠ 0 := by
      intro h
      have h' : ‖q ^ (k + 1)‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
      rw [norm_pow] at h'
      have hlt : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
      linarith
    have hne4 : 1 - q ^ (N - k) ≠ 0 := by
      intro h
      have h' : ‖q ^ (N - k)‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
      rw [norm_pow] at h'
      have hlt : ‖q‖ ^ (N - k) < 1 := pow_lt_one₀ (norm_nonneg q) hq (show N - k ≠ 0 by omega)
      linarith
    rw [hpN, hpk, hpd]
    field_simp [hne1, hne2, hne3, hne4]
    have hpow : q ^ (k + 1) * q ^ (N - k) = q ^ (N + 1) := by
      rw [← pow_add, show k + 1 + (N - k) = N + 1 by omega]
    linear_combination qPoch q N * hpow
  · by_cases h2 : k = N
    · subst h2
      rw [qbinom_self hq, qbinom_self hq, qbinom_of_gt q (Nat.lt_succ_self k), mul_zero, zero_add]
    · rw [qbinom_of_gt q (by omega), qbinom_of_gt q (by omega), qbinom_of_gt q (by omega),
        mul_zero, add_zero]

private lemma q_vandermonde {q : ℂ} (hq : ‖q‖ < 1) (a b m : ℕ) :
    ∑ i ∈ Finset.range (m + 1),
      q ^ ((a - i) * (m - i)) * qbinom q a i * qbinom q b (m - i) =
    qbinom q (a + b) m := by
  induction a generalizing m with
  | zero =>
    rw [Finset.sum_eq_single 0]
    · simp [qbinom_zero_right hq]
    · intro i _ hi
      rw [qbinom_of_gt q (by omega), mul_zero, zero_mul]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0
  | succ a ih =>
    cases m with
    | zero =>
      simp [qbinom_zero_right hq]
    | succ m =>
      rw [Finset.sum_range_succ']
      have hterm0 :
          q ^ ((a + 1 - 0) * (m + 1 - 0)) * qbinom q (a + 1) 0 * qbinom q b (m + 1 - 0) =
            q ^ (m + 1) * (q ^ ((a - 0) * (m + 1 - 0)) * qbinom q a 0 * qbinom q b (m + 1 - 0)) := by
        simp only [Nat.sub_zero, qbinom_zero_right hq, mul_one]
        rw [← mul_assoc, ← pow_add, Nat.add_mul, one_mul, Nat.add_comm]
      have hterm_succ : ∀ j ∈ Finset.range (m + 1),
          q ^ ((a + 1 - (j + 1)) * (m + 1 - (j + 1))) * qbinom q (a + 1) (j + 1) *
              qbinom q b (m + 1 - (j + 1)) =
            q ^ (m + 1) *
              (q ^ ((a - (j + 1)) * (m + 1 - (j + 1))) * qbinom q a (j + 1) *
                qbinom q b (m + 1 - (j + 1))) +
            q ^ ((a - j) * (m - j)) * qbinom q a j * qbinom q b (m - j) := by
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [qbinom_pascal hq a j, mul_add, add_mul, Nat.succ_sub_succ, Nat.succ_sub_succ]
        congr 1
        by_cases hja : j + 1 ≤ a
        · have hexp : (a - j) * (m - j) + (j + 1) = (m + 1) + (a - (j + 1)) * (m - j) := by
            have h1 : a - j = (a - (j + 1)) + 1 := by omega
            rw [h1, Nat.add_mul, one_mul]
            omega
          calc
            q ^ ((a - j) * (m - j)) * (q ^ (j + 1) * qbinom q a (j + 1)) * qbinom q b (m - j)
                = (q ^ ((a - j) * (m - j)) * q ^ (j + 1)) * qbinom q a (j + 1) * qbinom q b (m - j) := by
                  ring
            _ = q ^ ((m + 1) + (a - (j + 1)) * (m - j)) * qbinom q a (j + 1) * qbinom q b (m - j) := by
                  rw [← pow_add, hexp]
            _ = q ^ (m + 1) * (q ^ ((a - (j + 1)) * (m - j)) * qbinom q a (j + 1) * qbinom q b (m - j)) := by
                  rw [pow_add]; ring
        · rw [qbinom_of_gt q (by omega)]
          ring
      have hsum1 :
          ∑ x ∈ Finset.range (m + 1),
              q ^ ((a - (x + 1)) * (m + 1 - (x + 1))) * qbinom q a (x + 1) *
                qbinom q b (m + 1 - (x + 1)) +
            q ^ ((a - 0) * (m + 1 - 0)) * qbinom q a 0 * qbinom q b (m + 1 - 0) =
          ∑ i ∈ Finset.range (m + 1 + 1),
            q ^ ((a - i) * (m + 1 - i)) * qbinom q a i * qbinom q b (m + 1 - i) :=
        (Finset.sum_range_succ'
          (fun i => q ^ ((a - i) * (m + 1 - i)) * qbinom q a i * qbinom q b (m + 1 - i)) (m + 1)).symm
      rw [Finset.sum_congr rfl hterm_succ, Finset.sum_add_distrib, hterm0,
        show ∑ x ∈ Finset.range (m + 1),
            q ^ (m + 1) * (q ^ ((a - (x + 1)) * (m + 1 - (x + 1))) * qbinom q a (x + 1) *
              qbinom q b (m + 1 - (x + 1))) +
            ∑ x ∈ Finset.range (m + 1),
              q ^ ((a - x) * (m - x)) * qbinom q a x * qbinom q b (m - x) +
            q ^ (m + 1) * (q ^ ((a - 0) * (m + 1 - 0)) * qbinom q a 0 * qbinom q b (m + 1 - 0)) =
          q ^ (m + 1) *
            (∑ x ∈ Finset.range (m + 1),
              q ^ ((a - (x + 1)) * (m + 1 - (x + 1))) * qbinom q a (x + 1) *
                qbinom q b (m + 1 - (x + 1)) +
              q ^ ((a - 0) * (m + 1 - 0)) * qbinom q a 0 * qbinom q b (m + 1 - 0)) +
            ∑ x ∈ Finset.range (m + 1),
              q ^ ((a - x) * (m - x)) * qbinom q a x * qbinom q b (m - x) by
          rw [← Finset.mul_sum]; ring]
      rw [hsum1, ih (m + 1), ih m, ← qbinom_pascal hq (a + b) m,
        show a + 1 + b = a + b + 1 by omega]

private lemma quad_nonneg (r m : ℕ) : 0 ≤ (r : ℤ) ^ 2 - (r : ℤ) * m + (m : ℤ) ^ 2 := by
  nlinarith [sq_nonneg ((r : ℤ) - m)]

private lemma w_main : ∀ q : ℂ, ‖q‖ < 1 → ∀ r : ℕ,
    ∑ n1 ∈ Finset.range (r + 1), ∑ n2 ∈ Finset.range (r + 1),
      q ^ ((n1 : ℤ) ^ 2 + (n2 : ℤ) ^ 2 + (r : ℤ) ^ 2 + n1 * n2 - n1 * r) *
        qbinom q r n1 * qbinom q r n2 =
    ∑ m ∈ Finset.range (2 * r + 1),
      q ^ ((r : ℤ) ^ 2 - r * m + (m : ℤ) ^ 2) * qbinom q (2 * r) m := by
  intro q hq r
  have h1 :
      ∑ n1 ∈ Finset.range (r + 1), ∑ n2 ∈ Finset.range (r + 1),
        q ^ ((n1 : ℤ) ^ 2 + (n2 : ℤ) ^ 2 + (r : ℤ) ^ 2 + n1 * n2 - n1 * r) *
          qbinom q r n1 * qbinom q r n2 =
      ∑ m ∈ Finset.range (2 * r + 1),
        ∑ n1 ∈ Finset.range (m + 1),
          q ^ ((r : ℤ) ^ 2 - r * m + (m : ℤ) ^ 2) *
            (q ^ ((r - n1) * (m - n1)) * qbinom q r n1 * qbinom q r (m - n1)) := by
    rw [← Finset.sum_product']
    have hprod :
        ∑ p ∈ Finset.range (r + 1) ×ˢ Finset.range (r + 1),
          q ^ ((p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2 + (r : ℤ) ^ 2 + p.1 * p.2 - p.1 * r) *
            qbinom q r p.1 * qbinom q r p.2 =
        ∑ m ∈ Finset.range (2 * r + 1),
          ∑ p ∈ (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter (fun p => p.1 + p.2 = m),
            q ^ ((p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2 + (r : ℤ) ^ 2 + p.1 * p.2 - p.1 * r) *
              qbinom q r p.1 * qbinom q r p.2 := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2) ?_ _
      intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_range]
      omega
    rw [hprod]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hfilt :
        ∑ p ∈ (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter (fun p => p.1 + p.2 = m),
          q ^ ((p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2 + (r : ℤ) ^ 2 + p.1 * p.2 - p.1 * r) *
            qbinom q r p.1 * qbinom q r p.2 =
        ∑ n1 ∈ (Finset.range (m + 1)).filter (fun n1 => n1 ≤ r ∧ m - n1 ≤ r),
          q ^ ((r : ℤ) ^ 2 - r * m + (m : ℤ) ^ 2) *
            (q ^ ((r - n1) * (m - n1)) * qbinom q r n1 * qbinom q r (m - n1)) := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_filter] at hp1 hp2
        exact Prod.ext heq (by omega)
      · intro n1 hn1
        simp only [Finset.mem_filter, Finset.mem_range] at hn1
        refine ⟨(n1, m - n1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        have hp1r : p.1 ≤ r := by omega
        have hp2 : p.2 = m - p.1 := by omega
        rw [hp2]
        have hnn : 0 ≤ (r : ℤ) ^ 2 - r * m + (m : ℤ) ^ 2 := quad_nonneg r m
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnn
        have hexp : (p.1 : ℤ) ^ 2 + ((m - p.1 : ℕ) : ℤ) ^ 2 + (r : ℤ) ^ 2 +
            p.1 * (m - p.1 : ℕ) - p.1 * r =
            ((k + (r - p.1) * (m - p.1) : ℕ) : ℤ) := by
          push_cast [hp1r, show p.1 ≤ m by omega]
          linarith
        rw [hexp, hk, zpow_natCast, zpow_natCast, pow_add]
        ring
    rw [hfilt]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro n1 hn1 hnot
    simp only [Finset.mem_filter, Finset.mem_range, not_and] at hn1 hnot
    by_cases h1r : n1 ≤ r
    · have h2r : r < m - n1 := by have := hnot hn1 h1r; omega
      rw [qbinom_of_gt q h2r, mul_zero, mul_zero]
    · rw [qbinom_of_gt q (by omega), mul_zero, zero_mul, mul_zero]
  rw [h1]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum, q_vandermonde hq r r m, show r + r = 2 * r by omega]

end OMA.S_arxiv_2608_15219

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15219.main := OMA.S_arxiv_2608_15219.w_main
