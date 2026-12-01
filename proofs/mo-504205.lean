import OMAStatements.S_mo_504205

namespace OMA.X_mo_504205

theorem alt (N : ℕ) : ∀ b : ℕ → ℝ, (∀ i ≤ N, 0 < b i) → (∀ i < N, b (i + 1) < b i) →
    0 < ∑ i ∈ Finset.range (N + 1), (-1) ^ i * b i ∧
      ∑ i ∈ Finset.range (N + 1), (-1) ^ i * b i ≤ b 0 := by
  induction N with
  | zero =>
    intro b hp _
    simp [hp 0 le_rfl]
  | succ N ih =>
    intro b hp ha
    rw [Finset.sum_range_succ']
    obtain ⟨h1, h2⟩ := ih (fun i => b (i + 1)) (fun i hi => hp _ (by omega))
      (fun i hi => ha _ (by omega))
    have e : ∑ i ∈ Finset.range (N + 1), (-1 : ℝ) ^ (i + 1) * b (i + 1) =
        -∑ i ∈ Finset.range (N + 1), (-1) ^ i * b (i + 1) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [e, pow_zero, one_mul]
    have h3 := ha 0 (by omega)
    constructor <;> linarith

theorem altback (M : ℕ) : ∀ a : ℕ → ℝ, (∀ i ≤ M, 0 < a i) → (∀ i < M, a i < a (i + 1)) →
    0 < (-1) ^ M * ∑ i ∈ Finset.range (M + 1), (-1) ^ i * a i ∧
      (-1) ^ M * ∑ i ∈ Finset.range (M + 1), (-1) ^ i * a i ≤ a M := by
  induction M with
  | zero =>
    intro a hp _
    simp [hp 0 le_rfl]
  | succ M ih =>
    intro a hp ha
    obtain ⟨h1, h2⟩ := ih a (fun i hi => hp _ (by omega)) (fun i hi => ha _ (by omega))
    have h3 := ha M (by omega)
    have hu2 : ((-1 : ℝ) ^ M) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [Finset.sum_range_succ]
    have key : (-1 : ℝ) ^ (M + 1) * (∑ i ∈ Finset.range (M + 1), (-1) ^ i * a i +
        (-1) ^ (M + 1) * a (M + 1)) =
        a (M + 1) - (-1) ^ M * ∑ i ∈ Finset.range (M + 1), (-1) ^ i * a i := by
      rw [pow_succ]
      linear_combination (a (M + 1)) * hu2
    rw [key]
    constructor <;> linarith

end OMA.X_mo_504205

open OMA.X_mo_504205 in
theorem OMA.solution : type_of% @OMA.S_mo_504205.main := by
  intro n x
  unfold OMA.S_mo_504205.P
  by_cases hx : ∃ j ∈ Finset.range (n + 1), x = j
  · obtain ⟨j, hj, rfl⟩ := hx
    rw [Finset.sum_eq_single j]
    · apply mul_ne_zero (pow_ne_zero _ (by norm_num))
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      rw [sub_ne_zero]
      exact_mod_cast (Finset.ne_of_mem_erase hi).symm
    · intro k _ hkj
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hkj, hj⟩)
      simp
    · intro h
      exact absurd hj h
  · push_neg at hx
    have hQ : ∀ k ∈ Finset.range (n + 1), x - k ≠ 0 := fun k hk => sub_ne_zero.mpr (hx k hk)
    have hQ0 : ∏ j ∈ Finset.range (n + 1), (x - j) ≠ 0 := Finset.prod_ne_zero_iff.mpr hQ
    have hP : ∑ k ∈ Finset.range (n + 1), (-1) ^ k * ∏ j ∈ (Finset.range (n + 1)).erase k, (x - j) =
        (∏ j ∈ Finset.range (n + 1), (x - j)) *
          ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (1 / (x - k)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [← Finset.prod_erase_mul _ _ hk]
      field_simp [hQ k hk]
    rw [hP]
    apply mul_ne_zero hQ0
    set m := min (⌈x⌉₊) (n + 1) with hm
    have hmn : m ≤ n + 1 := min_le_right _ _
    have hlow : ∀ k, k < m → (k : ℝ) < x := fun k hk =>
      Nat.lt_ceil.mp (lt_of_lt_of_le hk (min_le_left _ _))
    have hup : ∀ k, m ≤ k → k ≤ n → x < k := by
      intro k hmk hkn
      have hnlt : ¬ (k : ℝ) < x := by
        intro hlt
        have : k < ⌈x⌉₊ := Nat.lt_ceil.mpr hlt
        omega
      rcases lt_or_eq_of_le (not_lt.mp hnlt) with h | h
      · exact h
      · exact absurd h (hx k (Finset.mem_range.mpr (by omega)))
    rw [← Finset.sum_range_add_sum_Ico _ hmn, Finset.sum_Ico_eq_sum_range]
    -- upper part
    set c : ℕ → ℝ := fun i => -(1 / (x - ((m + i : ℕ) : ℝ))) with hc
    have hU : ∑ i ∈ Finset.range (n + 1 - m), (-1 : ℝ) ^ (m + i) * (1 / (x - ((m + i : ℕ) : ℝ))) =
        -((-1) ^ m * ∑ i ∈ Finset.range (n + 1 - m), (-1) ^ i * c i) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hc, pow_add]
      ring
    rw [hU]
    have hT : 0 ≤ ∑ i ∈ Finset.range (n + 1 - m), (-1 : ℝ) ^ i * c i ∧
        (m = 0 → 0 < ∑ i ∈ Finset.range (n + 1 - m), (-1 : ℝ) ^ i * c i) := by
      rcases Nat.eq_zero_or_pos (n + 1 - m) with h0 | hpos
      · rw [h0]
        refine ⟨by simp, fun hm0 => by omega⟩
      · obtain ⟨N, hN⟩ : ∃ N, n + 1 - m = N + 1 := ⟨n - m, by omega⟩
        rw [hN]
        have := alt N c (by
            intro i hi
            rw [hc]
            have : x < ((m + i : ℕ) : ℝ) := hup (m + i) (by omega) (by omega)
            have h2 : x - ((m + i : ℕ) : ℝ) < 0 := by linarith
            have h3 : 1 / (x - ((m + i : ℕ) : ℝ)) < 0 := one_div_neg.mpr h2
            linarith)
          (by
            intro i hi
            rw [hc]
            have : x < ((m + i : ℕ) : ℝ) := hup (m + i) (by omega) (by omega)
            have h2 : x - ((m + i : ℕ) : ℝ) < 0 := by linarith
            have h4 : x - ((m + (i + 1) : ℕ) : ℝ) < x - ((m + i : ℕ) : ℝ) := by
              push_cast; linarith
            have h5 := one_div_lt_one_div_of_neg_of_lt h2 h4
            linarith)
        exact ⟨le_of_lt this.1, fun _ => this.1⟩
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · have h1 := hT.2 hm0
      rw [hm0]
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add]
      rw [hm0] at h1
      intro h
      linarith
    · obtain ⟨M, hM⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
      have hL := altback M (fun k => 1 / (x - k))
        (by
          intro i hi
          have : (i : ℝ) < x := hlow i (by omega)
          have : 0 < x - i := by linarith
          positivity)
        (by
          intro i hi
          have h1 : ((i + 1 : ℕ) : ℝ) < x := hlow (i + 1) (by omega)
          have h2 : 0 < x - ((i + 1 : ℕ) : ℝ) := by linarith
          have h3 : x - ((i + 1 : ℕ) : ℝ) < x - (i : ℝ) := by push_cast; linarith
          exact one_div_lt_one_div_of_lt h2 h3)
      have hu2 : ((-1 : ℝ) ^ M) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [hM]
      rw [hM] at hT
      intro h
      have key : (-1 : ℝ) ^ M * (∑ i ∈ Finset.range (M + 1), (-1) ^ i * (1 / (x - i)) +
          -((-1) ^ (M + 1) * ∑ i ∈ Finset.range (n + 1 - (M + 1)), (-1) ^ i * c i)) =
          (-1) ^ M * ∑ i ∈ Finset.range (M + 1), (-1) ^ i * (1 / (x - i)) +
            ∑ i ∈ Finset.range (n + 1 - (M + 1)), (-1) ^ i * c i := by
        rw [pow_succ]
        linear_combination (∑ i ∈ Finset.range (n + 1 - (M + 1)), (-1 : ℝ) ^ i * c i) * hu2
      rw [h, mul_zero] at key
      linarith [hL.1, hT.1]
