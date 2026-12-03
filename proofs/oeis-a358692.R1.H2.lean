import OMAReductions.R_oeis_a358692_R1
import Mathlib

open OMA.S_oeis_a358692

theorem OMA.solution : OMA.R_oeis_a358692_R1.H2 := by
  have hp1 : Nat.nth Nat.Prime 1 = 3 := by
    have hc3 : Nat.count Nat.Prime 3 = 1 := by decide
    rw [← Nat.nth_count (show Nat.Prime 3 by norm_num), hc3]
  have hp3 : Nat.nth Nat.Prime 3 = 7 := by
    have hc7 : Nat.count Nat.Prime 7 = 3 := by decide
    rw [← Nat.nth_count (show Nat.Prime 7 by norm_num), hc7]
  unfold OMA.R_oeis_a358692_R1.H2
  simp [g, s, hp1, hp3]
