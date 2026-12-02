import OMAStatements.S_mo_395813
import Mathlib
open Metric in
theorem OMA.solution : type_of% @OMA.S_mo_395813.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro c r hr hsub
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ hsub
      (fun n => nonempty_closedBall.2 (hr n)) (isCompact_closedBall _ _) (fun n => isClosed_closedBall)
  · intro c r hr hsub
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ hsub
      (fun n => nonempty_closedBall.2 (hr n)) (isCompact_closedBall _ _) (fun n => isClosed_closedBall)
  · intro h
    set x : ℝ := Real.sqrt 2 with hx
    have hc : ∀ n : ℕ, ∃ q : ℚ, |(q : ℝ) - x| ≤ (1/2 : ℝ) ^ n := by
      intro n
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - (1/2 : ℝ) ^ n < x by
        have : (0 : ℝ) < (1/2) ^ n := by positivity
        linarith)
      refine ⟨q, ?_⟩
      rw [abs_le]; constructor <;> linarith
    choose c hc using hc
    have key := h c (fun n => 3 * (1/2 : ℝ) ^ n) (fun n => by positivity) (by
      intro n y hy
      rw [mem_closedBall, Rat.dist_eq] at hy ⊢
      have h1 := hc n
      have h2 := hc (n + 1)
      have e : (1/2 : ℝ) ^ (n + 1) = (1/2) ^ n / 2 := by rw [pow_succ]; ring
      rw [e] at h2 hy
      calc |(y : ℝ) - c n| = |((y : ℝ) - c (n+1)) + ((c (n+1) : ℝ) - x) + (x - c n)| := by ring_nf
        _ ≤ |(y : ℝ) - c (n+1)| + |((c (n+1) : ℝ) - x)| + |x - c n| := abs_add_three _ _ _
        _ ≤ 3 * ((1/2 : ℝ) ^ n / 2) + (1/2 : ℝ) ^ n / 2 + (1/2) ^ n := by
            rw [abs_sub_comm x]; linarith
        _ = 3 * (1/2 : ℝ) ^ n := by ring)
    obtain ⟨q, hq⟩ := key
    rw [Set.mem_iInter] at hq
    have hb : ∀ n : ℕ, |(q : ℝ) - x| ≤ 4 * (1/2 : ℝ) ^ n := by
      intro n
      have h1 := hq n
      rw [mem_closedBall, Rat.dist_eq] at h1
      have h2 := hc n
      calc |(q : ℝ) - x| = |((q : ℝ) - c n) + ((c n : ℝ) - x)| := by ring_nf
        _ ≤ |(q : ℝ) - c n| + |(c n : ℝ) - x| := abs_add_le _ _
        _ ≤ 4 * (1/2 : ℝ) ^ n := by linarith
    have hzero : |(q : ℝ) - x| = 0 := by
      by_contra hne
      have hpos : 0 < |(q : ℝ) - x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < |(q : ℝ) - x| / 4 by positivity)
        (show (1/2 : ℝ) < 1 by norm_num)
      have := hb n
      linarith
    have : (q : ℝ) = x := by
      have := abs_eq_zero.1 hzero; linarith
    exact irrational_sqrt_two ⟨q, this⟩
