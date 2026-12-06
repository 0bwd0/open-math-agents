import OMAReductions.R_Erdos695_erdos_695_variants_upperBound_R1_H2_R1

/-! A logarithmic increment bound gives growth of order n log n. -/

-- Step Erdos695.erdos_695.variants.upperBound.R1.H2.R1.H2
-- Credit: @DTitovAI

open Real

theorem OMA.solution : OMA.R_Erdos695_erdos_695_variants_upperBound_R1_H2_R1.H2 := by
  intro C hC y hy0 hy hstep
  let B := C + 2
  have hB2 : 2 ≤ B := by dsimp [B]; linarith
  have hB0 : 0 < B := by linarith
  have hCB : C ≤ B := by dsimp [B]; linarith
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hlogB : 0 ≤ log B := log_nonneg (by linarith)
  have hconst : 0 ≤ 2 * C * log B := mul_nonneg (by positivity) hlogB
  have hlog_sq (u : ℝ) : log (u ^ 2) = 2 * log u := by
    norm_num [log_pow]
  have hquad (n : ℕ) : y n ≤ (B * ((n : ℝ) + 1)) ^ 2 := by
    induction n with
    | zero =>
        simp only [Nat.cast_zero, zero_add, mul_one]
        have hlog2le := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        have hBsq : (2 : ℝ) ^ 2 ≤ B ^ 2 := by gcongr
        linarith
    | succ n ih =>
        let u := B * ((n : ℝ) + 1)
        have hu : 0 < u := by dsimp [u]; positivity
        have hlog : log (y n) ≤ 2 * u := by
          calc
            log (y n) ≤ log (u ^ 2) := log_le_log (hy n) ih
            _ = 2 * log u := hlog_sq u
            _ ≤ 2 * u := by linarith [log_le_sub_one_of_pos hu]
        calc
          y (n + 1) ≤ y n + C * log (y n) := hstep n
          _ ≤ u ^ 2 + C * (2 * u) := add_le_add ih (mul_le_mul_of_nonneg_left hlog hC)
          _ ≤ u ^ 2 + B * (2 * u) := by gcongr
          _ ≤ (B * (((n + 1 : ℕ) : ℝ) + 1)) ^ 2 := by
            push_cast
            dsimp [u]
            nlinarith only [sq_nonneg B]
  let K := 1 + log 2 + 2 * C * log B
  have hK : 0 < K := by dsimp [K]; linarith
  let D := K / log 2 + 2 * C
  have hD : 0 < D := add_pos_of_pos_of_nonneg (div_pos hK hlog2) (by positivity)
  have hKle (n : ℕ) : K ≤ K / log 2 * log ((n : ℝ) + 2) := by
    calc
      K = K / log 2 * log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
      _ ≤ K / log 2 * log ((n : ℝ) + 2) := by
        have hn : 0 ≤ (n : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left
          (log_le_log (by norm_num) (by linarith)) (div_nonneg hK.le hlog2.le)
  have hinc (n : ℕ) : C * log (y n) ≤ D * log ((n : ℝ) + 2) := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hlogs : log (y n) ≤ 2 * (log B + log ((n : ℝ) + 1)) := by
      calc
        log (y n) ≤ log ((B * ((n : ℝ) + 1)) ^ 2) := log_le_log (hy n) (hquad n)
        _ = 2 * (log B + log ((n : ℝ) + 1)) := by rw [hlog_sq, log_mul hB0.ne' hn.ne']
    have hmono : log ((n : ℝ) + 1) ≤ log ((n : ℝ) + 2) :=
      log_le_log hn (by linarith)
    calc
      C * log (y n) ≤ C * (2 * (log B + log ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hlogs hC
      _ ≤ K + 2 * C * log ((n : ℝ) + 2) := by
        dsimp [K]
        nlinarith only [hlog2, mul_le_mul_of_nonneg_left hmono hC]
      _ ≤ K / log 2 * log ((n : ℝ) + 2) + 2 * C * log ((n : ℝ) + 2) :=
        add_le_add (hKle n) le_rfl
      _ = D * log ((n : ℝ) + 2) := by dsimp [D]; ring
  refine ⟨D, hD, ?_⟩
  intro n
  induction n with
  | zero =>
      simp only [Nat.cast_zero, zero_add, mul_one]
      refine hy0.trans (show 1 + log 2 ≤ D * log 2 from ?_)
      calc
        1 + log 2 ≤ K := by dsimp [K]; linarith
        _ ≤ K / log 2 * log 2 := by simpa using hKle 0
        _ ≤ D * log 2 := by
          dsimp [D]
          rw [add_mul]
          linarith [mul_nonneg (show 0 ≤ 2 * C by positivity) hlog2.le]
  | succ n ih =>
      calc
        y (n + 1) ≤ y n + C * log (y n) := hstep n
        _ ≤ D * ((n : ℝ) + 1) * log ((n : ℝ) + 2) + D * log ((n : ℝ) + 2) :=
          add_le_add ih (hinc n)
        _ = D * ((n : ℝ) + 2) * log ((n : ℝ) + 2) := by ring
        _ ≤ D * (((n + 1 : ℕ) : ℝ) + 1) * log (((n + 1 : ℕ) : ℝ) + 2) := by
          rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact log_le_log (by positivity) (by push_cast; linarith)
