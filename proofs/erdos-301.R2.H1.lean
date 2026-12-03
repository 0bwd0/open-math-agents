import OMAReductions.R_erdos_301_R2

open Filter

theorem OMA.solution : OMA.R_erdos_301_R2.H1 := by
  intro hcore
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / (2 * ε))
  set m := max m₀ 1
  have hm1 : 1 ≤ m := le_max_right m₀ 1
  have hm_gt : 1 / (2 * ε) < (m : ℝ) :=
    lt_of_lt_of_le hm₀ (by exact_mod_cast le_max_left m₀ 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  obtain ⟨N₀, hN₀⟩ := hcore m hm1
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hN1, hlo, hhi⟩ := hN₀ N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hloR : (m : ℝ) * (N : ℝ) ≤ 2 * (m : ℝ) * (OMA.S_erdos_301.f N : ℝ) + (N : ℝ) := by
    exact_mod_cast hlo
  have hhiR : 2 * (m : ℝ) * (OMA.S_erdos_301.f N : ℝ) ≤ (m : ℝ) * (N : ℝ) + (N : ℝ) := by
    exact_mod_cast hhi
  have h2mN : (0 : ℝ) < 2 * (m : ℝ) * (N : ℝ) := by positivity
  have hdiff : (OMA.S_erdos_301.f N : ℝ) / (N : ℝ) - 1 / 2 =
      (2 * (m : ℝ) * (OMA.S_erdos_301.f N : ℝ) - (m : ℝ) * (N : ℝ)) / (2 * (m : ℝ) * (N : ℝ)) := by
    field_simp
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos h2mN]
  have habs : |2 * (m : ℝ) * (OMA.S_erdos_301.f N : ℝ) - (m : ℝ) * (N : ℝ)| ≤ (N : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  have hle : |2 * (m : ℝ) * (OMA.S_erdos_301.f N : ℝ) - (m : ℝ) * (N : ℝ)| / (2 * (m : ℝ) * (N : ℝ)) ≤
      1 / (2 * (m : ℝ)) := by
    rw [div_le_div_iff₀ h2mN (by positivity)]
    nlinarith
  have hlt : 1 / (2 * (m : ℝ)) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (m : ℝ) * (2 * ε) := (div_lt_iff₀ (by positivity)).mp hm_gt
    linarith
  exact lt_of_le_of_lt hle hlt
