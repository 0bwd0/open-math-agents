import OMAStatements.S_mo_253840

/-!
# Proof of MathOverflow 253840: Universal bound on the Pareto-sum integrand
-/

theorem OMA.solution : type_of% @OMA.S_mo_253840.main := by
  intro k alpha y halpha hy
  have hsum : (k : ℝ) ≤ ∑ i : Fin k, y i := by
    have h1 : (∑ _i : Fin k, (1 : ℝ)) ≤ ∑ i : Fin k, y i :=
      Finset.sum_le_sum fun i _ => hy i
    simpa using h1
  have hk_pos : 0 < 1 + (k : ℝ) := by positivity
  have hden_le : 1 + (k : ℝ) ≤ 1 + ∑ i : Fin k, y i := by linarith
  have hden_pos : 0 < 1 + ∑ i : Fin k, y i := by linarith
  have hdiv_nonneg : 0 ≤ 1 / (1 + ∑ i : Fin k, y i) := by positivity
  have hdiv_le : 1 / (1 + ∑ i : Fin k, y i) ≤ 1 / (1 + (k : ℝ)) :=
    one_div_le_one_div_of_le hk_pos hden_le
  have hrpow_le :
      (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2) ≤ (1 / (1 + (k : ℝ))) ^ (alpha / 2) :=
    Real.rpow_le_rpow hdiv_nonneg hdiv_le (by positivity)
  have hrpow_nonneg : 0 ≤ (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2) :=
    Real.rpow_nonneg hdiv_nonneg _
  have hbase_ge_one : 1 ≤ 1 + (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2) := by linarith
  have hbase_le :
      1 + (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2) ≤
        1 + (1 / (1 + (k : ℝ))) ^ (alpha / 2) := by linarith
  have hpow_ge_one :
      1 ≤ (1 + (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2)) ^ (k + 1) :=
    one_le_pow₀ hbase_ge_one
  have hpow_le :
      (1 + (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2)) ^ (k + 1) ≤
        (1 + (1 / (1 + (k : ℝ))) ^ (alpha / 2)) ^ (k + 1) :=
    pow_le_pow_left₀ (by positivity) hbase_le (k + 1)
  refine ⟨?_, ?_⟩
  · simpa [OMA.S_mo_253840.lower, OMA.S_mo_253840.f] using
      one_div_le_one_div_of_le (by positivity) hpow_le
  · simpa [OMA.S_mo_253840.f] using
      div_le_one_of_le₀ hpow_ge_one (by positivity)
