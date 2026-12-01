import OMAReductions.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1
-- Credit: @Oceanswave

/-!
Since `2 ^ (Nat.log 2 a) ≤ a`, taking logarithms yields `(Nat.log 2 a : ℝ) ≤ Real.log a / Real.log 2`,
converting the binary-logarithm integer bound into the natural-logarithm real bound with constant `C / Real.log 2 ^ 2`.
-/

theorem OMA.solution :
    OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨(C : ℝ) / Real.log 2 ^ 2, fun a b hb hba => ?_⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ Nat.log 2 a ≤ (a : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog : (Nat.log 2 a : ℝ) * Real.log 2 ≤ Real.log (a : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow
  have hsq : (Nat.log 2 a : ℝ) ^ 2 ≤ Real.log (a : ℝ) ^ 2 / Real.log 2 ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((le_div_iff₀ hlog2).mpr hlog) 2
  have hle : (OMA.S_opg_a_discrete_iteration_related_to_pierce_expansions.pierceLength a b : ℝ) ≤
      (C : ℝ) * (Nat.log 2 a : ℝ) ^ 2 := by
    exact_mod_cast hC a b hb hba
  calc (OMA.S_opg_a_discrete_iteration_related_to_pierce_expansions.pierceLength a b : ℝ)
      ≤ (C : ℝ) * (Nat.log 2 a : ℝ) ^ 2 := hle
    _ ≤ (C : ℝ) * (Real.log (a : ℝ) ^ 2 / Real.log 2 ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg C)
    _ = (C : ℝ) / Real.log 2 ^ 2 * Real.log (a : ℝ) ^ 2 := by ring
