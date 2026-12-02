import OMAStatements.S_mo_266008

theorem OMA.solution : type_of% @OMA.S_mo_266008.main := by
  intro S f Y h hY
  refine le_trans (Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)) hY
  · have := h p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast this.1.two_le
    have : f p / p ≤ 1 := by rw [div_le_one (by linarith)]; linarith [h p hp |>.2.2]
    have h1 : f p / p < 1 := by
      rw [div_lt_one (by linarith)]; nlinarith [(h p hp).2.2, (h p hp).2.1]
    exact inv_nonneg.2 (by linarith)
  · have hp := h p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.1.two_le
    have hf : f p / p ≤ f p := div_le_self hp.2.1 (by linarith)
    have h1 : 0 < 1 - f p := by linarith [hp.2.2]
    exact inv_anti₀ h1 (by linarith)
