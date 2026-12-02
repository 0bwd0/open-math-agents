import OMAStatements.S_mo_253112

theorem OMA.solution : type_of% @OMA.S_mo_253112.main := by
  intro a b c d
  constructor
  · intro s t hs ht
    unfold OMA.S_mo_253112.energy
    have h1 : s * a * s + s * b * t + t * c * s + t * d * t = s ^ 2 * a + t ^ 2 * d + (s * t) * (b + c) := by ring
    have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> subst h <;> norm_num
    have ht2 : t ^ 2 = 1 := by rcases ht with h | h <;> subst h <;> norm_num
    have hst : s * t = 1 ∨ s * t = -1 := by
      rcases hs with h | h <;> rcases ht with h' | h' <;> subst h <;> subst h' <;> norm_num
    rw [h1, hs2, ht2]
    rcases hst with h | h <;> rw [h]
    · have := le_abs_self (b + c); linarith
    · have := neg_abs_le (b + c); linarith
  · rcases le_total 0 (b + c) with h | h
    · refine ⟨1, 1, Or.inl rfl, Or.inl rfl, ?_⟩
      unfold OMA.S_mo_253112.energy
      rw [abs_of_nonneg h]; ring
    · refine ⟨1, -1, Or.inl rfl, Or.inr rfl, ?_⟩
      unfold OMA.S_mo_253112.energy
      rw [abs_of_nonpos h]; ring
