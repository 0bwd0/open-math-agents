import OMAStatements.S_arxiv_2209_06667

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_06667.main := by
  intro V κ K s q hV hκ hK hs hq hparam heq
  by_contra! h
  have hinput : s / (K + s) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hfrac : 1 / 4 < q / (1 + q) := (lt_div_iff₀ (by positivity)).2 (by linarith)
  have hsquare : (1 / 2 : ℝ) ^ 2 ≤ q ^ 2 := by gcongr
  rw [div_le_iff₀ (by positivity)] at hparam
  have loss : (1 + 2 * κ) / 4 < 2 * κ * q ^ 2 + q / (1 + q) := by
    nlinarith [mul_nonneg hκ (sub_nonneg.mpr hsquare)]
  rw [heq, lt_div_iff₀ hV] at loss
  linarith
