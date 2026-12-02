import OMAStatements.S_mo_360638

open OMA.S_mo_360638 Filter
theorem OMA.solution : type_of% @OMA.S_mo_360638.main := by
  intro a x ha ha'
  have hb (n : ℕ) : |orbit a x n| ≤ a^n*|x| := by
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      rw [orbit, step]
      split_ifs
      · simp only [abs_zero]; positivity
      · rw [abs_mul, abs_of_pos ha, pow_succ]
        calc
          a * |orbit a x n| ≤ a * (a^n*|x|) := mul_le_mul_of_nonneg_left ih ha.le
          _ = _ := by ring
  refine ⟨hb, ?_⟩
  apply squeeze_zero_norm' (Filter.Eventually.of_forall hb)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha').mul_const |x|
