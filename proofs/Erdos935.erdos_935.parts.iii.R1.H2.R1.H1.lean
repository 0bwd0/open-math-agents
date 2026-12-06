import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R1

open Filter
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1.H1 := by
  intro hcore
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk0, Nat.cast_zero] at hk
    linarith [div_pos one_pos hε]
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  obtain ⟨N, hN⟩ := hcore k hk_pos
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hprod : ∏ m ∈ Finset.Icc n (n + 2), m = n * (n + 1) * (n + 2) := by
    have hset : Finset.Icc n (n + 2) = {n, n + 1, n + 2} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hset, Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]
    ring
  rw [Real.dist_eq, sub_zero, hprod, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))]
  have hn3_pos : (0 : ℝ) < (n : ℝ) ^ 3 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hboundR : (k : ℝ) * (Erdos367.B 2 (n * (n + 1) * (n + 2)) : ℝ) ≤ (n : ℝ) ^ 3 := by
    exact_mod_cast hN n hnN
  have hle : (Erdos367.B 2 (n * (n + 1) * (n + 2)) : ℝ) / (n : ℝ) ^ 3 ≤ 1 / (k : ℝ) := by
    rw [div_le_div_iff₀ hn3_pos hk_posR]
    linarith
  have hlt : 1 / (k : ℝ) < ε := by
    rw [div_lt_iff₀ hk_posR]
    have h1 := (div_lt_iff₀ hε).mp hk
    linarith
  exact lt_of_le_of_lt hle hlt
