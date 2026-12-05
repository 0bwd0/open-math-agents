import OMAStatements.S_mo_434832
import Mathlib

/-!
For n = 0 the totient is 0 and everything divides 0. For n > 0 the unit group of ZMod n is finite
of cardinality φ(n), and the order of an element divides the cardinality of the group.
-/

theorem OMA.solution : type_of% @OMA.S_mo_434832.main := by
  intro n a
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : NeZero n := ⟨hn.ne'⟩
    rw [← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
