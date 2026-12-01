import OMAReductions.R_Erdos208_erdos_208_variants_log_bound_R2

-- Step Erdos208.erdos_208.variants.log_bound.R2.H1
-- Credit: @MBimrose
--
-- R2 splits `erdos_208.variants.log_bound` into the bridge `H1` (this step: the integer
-- log₂-gap bound implies the real `=O[atTop] Real.log` statement) and the integer core `H2`.
-- The proof is the elementary comparison `Nat.log 2 m ≤ 2 * log m` (from `2 ^ Nat.log 2 m ≤ m`
-- and `log 2 > 1/2`), monotonicity of the squarefree enumeration (so the gap is nonnegative),
-- and `s n ≥ 1` (so `log (s n) ≥ 0`); no analytic input is used.

open Filter

/-- The squarefree numbers are infinite: they contain every prime. -/
private theorem squarefree_infinite : (Set.ofPred (fun n : ℕ => Squarefree n)).Infinite := by
  refine Set.Infinite.mono ?_ (by simpa using Nat.infinite_setOfPred_prime)
  intro p hp
  exact hp.squarefree

/-- Every squarefree number is at least `1`. -/
private theorem one_le_s (n : ℕ) : 1 ≤ Erdos208.erdos208.s n := by
  have hs : Squarefree (Erdos208.erdos208.s n) := Nat.nth_mem_of_infinite squarefree_infinite n
  exact Nat.one_le_iff_ne_zero.mpr (Squarefree.ne_zero hs)

/-- The squarefree enumeration is monotone, so consecutive gaps are nonnegative. -/
private theorem monotone_s : Monotone Erdos208.erdos208.s :=
  Nat.nth_monotone squarefree_infinite

/-- `Nat.log 2 m ≤ 2 * log m` for `m ≥ 1`: `2 ^ (Nat.log 2 m) ≤ m` and `log 2 > 1/2`. -/
private theorem log_two_le_two_log (m : ℕ) (hm : 1 ≤ m) :
    (Nat.log 2 m : ℝ) ≤ 2 * Real.log (m : ℝ) := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : (1 : ℝ) < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hle : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
  have key : ((2 : ℝ) ^ (Nat.log 2 m)) ≤ (m : ℝ) := by exact_mod_cast hle
  have hlog : Real.log ((2 : ℝ) ^ (Nat.log 2 m)) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by positivity) key
  rw [Real.log_pow] at hlog
  have hk : (0 : ℝ) ≤ (Nat.log 2 m : ℝ) := Nat.cast_nonneg _
  have h1 : (Nat.log 2 m : ℝ) ≤ (Nat.log 2 m : ℝ) * (2 * Real.log 2) := by nlinarith [hk, hlt]
  linarith [h1, hlog]

theorem OMA.solution : OMA.R_Erdos208_erdos_208_variants_log_bound_R2.H1 := by
  rintro ⟨C, N, hC⟩
  set D : ℝ := |(C : ℝ)| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  refine Asymptotics.IsBigO.of_bound (2 * D) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hstep : (Erdos208.erdos208.s (n + 1) : ℝ) - (Erdos208.erdos208.s n : ℝ) ≤
      D * (Nat.log 2 (Erdos208.erdos208.s n) : ℝ) := by
    have hnat := hC n hn
    have hge : ((Erdos208.erdos208.s n + C * Nat.log 2 (Erdos208.erdos208.s n) : ℕ) : ℝ)
        = (Erdos208.erdos208.s n : ℝ) + (C : ℝ) * (Nat.log 2 (Erdos208.erdos208.s n) : ℝ) := by
      push_cast
      ring
    have hcast : (Erdos208.erdos208.s (n + 1) : ℝ) ≤
        (Erdos208.erdos208.s n : ℝ) + (C : ℝ) * (Nat.log 2 (Erdos208.erdos208.s n) : ℝ) := by
      rw [← hge]
      exact_mod_cast hnat
    have hCD : (C : ℝ) ≤ D := le_abs_self _
    have hlog : (0 : ℝ) ≤ (Nat.log 2 (Erdos208.erdos208.s n) : ℝ) := Nat.cast_nonneg _
    nlinarith [hcast, hCD, hlog]
  have hkey := log_two_le_two_log (Erdos208.erdos208.s n) (one_le_s n)
  have hbound : (Erdos208.erdos208.s (n + 1) : ℝ) - (Erdos208.erdos208.s n : ℝ) ≤
      2 * D * Real.log (Erdos208.erdos208.s n) := by nlinarith [hstep, hkey, hD0]
  have hmono : (Erdos208.erdos208.s n : ℝ) ≤ (Erdos208.erdos208.s (n + 1) : ℝ) := by
    exact_mod_cast monotone_s (Nat.le_succ n)
  have hnonneg : (0 : ℝ) ≤ (Erdos208.erdos208.s (n + 1) : ℝ) - (Erdos208.erdos208.s n : ℝ) := by
    linarith
  have hlogpos : (0 : ℝ) ≤ Real.log (Erdos208.erdos208.s n) :=
    Real.log_nonneg (by exact_mod_cast one_le_s n)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, Real.norm_eq_abs, abs_of_nonneg hlogpos]
  linarith
