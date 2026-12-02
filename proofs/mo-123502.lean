import OMAStatements.S_mo_123502
import Mathlib
theorem OMA.mo123502_step (B a d i : ℕ) :
    (a + (i + 1) * d) % B = ((a + i * d) % B + d % B) % B := by
  rw [show a + (i + 1) * d = (a + i * d) + d by ring, Nat.add_mod]

theorem OMA.mo123502_digit0 (k B a d : ℕ) (hB : 2 * k ≤ B) (hd : d % B ≠ 0)
    (h : ∀ i ≤ k, (a + i * d) % B < k) : False := by
  have hBpos : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h0 | h0
    · subst h0
      have := h 0 (Nat.zero_le _)
      omega
    · exact h0
  have he : d % B < B := Nat.mod_lt _ hBpos
  by_cases hek : d % B < k
  · have claim : ∀ i ≤ k, i ≤ (a + i * d) % B := by
      intro i
      induction i with
      | zero => intro _; exact Nat.zero_le _
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := h i (by omega)
        rw [OMA.mo123502_step, Nat.mod_eq_of_lt (by omega)]
        omega
    have := claim k le_rfl
    have := h k le_rfl
    omega
  · have claim : ∀ i ≤ k, (a + i * d) % B + i ≤ (a + 0 * d) % B := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := h i (by omega)
        have h3 := h (i + 1) hi
        rw [OMA.mo123502_step] at h3 ⊢
        by_cases hlt : (a + i * d) % B + d % B < B
        · rw [Nat.mod_eq_of_lt hlt] at h3
          omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
    have := claim k le_rfl
    have := h 0 (by omega)
    omega

theorem OMA.solution : type_of% @OMA.S_mo_123502.main := by
  intro k B hB a d hd
  induction d using Nat.strong_induction_on generalizing a with
  | _ d ih =>
  intro h
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have := h 0 le_rfl 0
    omega
  by_cases hdm : d % B = 0
  · have hB2 : 2 ≤ B := by omega
    obtain ⟨d', rfl⟩ := Nat.dvd_of_mod_eq_zero hdm
    have hd' : 0 < d' := by
      rcases Nat.eq_zero_or_pos d' with h0 | h0
      · subst h0; simp at hd
      · exact h0
    have hlt : d' < B * d' := by nlinarith
    refine ih d' hlt (a / B) hd' ?_
    intro i hi j
    have := h i hi (j + 1)
    rw [pow_succ', ← Nat.div_div_eq_div_mul,
      show a + i * (B * d') = a + B * (i * d') by ring,
      Nat.add_mul_div_left _ _ (by omega)] at this
    exact this
  · exact OMA.mo123502_digit0 k B a d hB hdm (fun i hi => by
      have := h i hi 0
      simpa using this)

