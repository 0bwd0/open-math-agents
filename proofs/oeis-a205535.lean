import OMAStatements.S_oeis_a205535
import Mathlib

open OMA.S_oeis_a205535

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a205535.main) := by
  intro h
  have hn : ¬ ∃ y : ℕ, y ≤ 2 ∧ test 2 y := by
    rintro ⟨y, hy, ht⟩
    have hj := ht.1
    interval_cases y <;> norm_num at hj
  have ha : a 2 = -1 := by simp [a, hn]
  exact ((h 2 (by decide)).mp ha) Nat.prime_two
