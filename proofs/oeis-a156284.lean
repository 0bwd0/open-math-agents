import OMAStatements.S_oeis_a156284

open OMA.S_oeis_a156284

lemma opus54_a156284_lt (k p q : ℕ) (hp : p ∈ A156284) (hq : q ∈ A156284) (hlt : q < p) :
    p + q ≠ 2 ^ k := by
  intro hsum
  obtain ⟨pp, po, ps⟩ := hp
  obtain ⟨qp, qo, qs⟩ := hq
  have hq3 : 3 ≤ q := by
    have := qp.two_le
    rcases qo with ⟨t, ht⟩
    omega
  have hk3 : 3 ≤ k := by
    by_contra h
    push_neg at h
    interval_cases k <;> simp at hsum <;> omega
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hlo : 2 ^ (k - 1) < p := by omega
  have hhi : p < 2 ^ k := by omega
  rw [Survives] at ps
  apply ps k hk3 hlo hhi
  have hqe : 2 ^ k - p = q := by omega
  rw [hqe]
  exact ⟨qp, qs⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a156284.main := by
  intro k p q hp hq
  rcases lt_trichotomy q p with h | h | h
  · exact opus54_a156284_lt k p q hp hq h
  · subst h
    intro hsum
    obtain ⟨pp, po, _⟩ := hp
    have h2 : 2 ∣ 2 ^ k := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp at hsum; have := pp.two_le; omega
      · exact dvd_pow_self 2 (by omega)
    -- q + q = 2 ^ k, so q = 2 ^ (k - 1); q odd forces k = 1, q = 1
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp at hsum; have := pp.two_le; omega
      · exact hk
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hq : q = 2 ^ (k - 1) := by omega
    rcases Nat.eq_zero_or_pos (k - 1) with hk1 | hk1
    · rw [hk1] at hq; simp at hq; have := pp.two_le; omega
    · have : 2 ∣ q := by rw [hq]; exact dvd_pow_self 2 (by omega)
      rcases po with ⟨t, ht⟩
      omega
  · rw [add_comm]; exact opus54_a156284_lt k q p hq hp h
