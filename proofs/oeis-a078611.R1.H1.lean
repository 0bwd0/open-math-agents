import OMAReductions.R_oeis_a078611_R1

theorem a078611_check : ∀ p < 501, p.Prime → 3 < p → ∃ k < p, 0 < k ∧ (p - k).Prime ∧ (p + k).Prime := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a078611_R1.H1 := by
  intro p hp h3 h500
  obtain ⟨k, hk, h0, h1, h2⟩ := a078611_check p (by omega) hp h3
  exact ⟨k, h0, hk, h1, h2⟩
