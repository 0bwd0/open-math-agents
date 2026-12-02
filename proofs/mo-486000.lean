import OMAStatements.S_mo_486000
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486000.main := by
  intro p hp h5 h
  have := Fact.mk hp
  obtain ⟨x, y, z, hne, heq⟩ := h p hp (by omega)
  have hx : x ≠ 0 := fun h0 => hne (by simp [h0])
  have hy : y ≠ 0 := fun h0 => hne (by simp [h0])
  have hz : z ≠ 0 := fun h0 => hne (by simp [h0])
  rw [ZMod.pow_card_sub_one_eq_one hx, ZMod.pow_card_sub_one_eq_one hy,
    ZMod.pow_card_sub_one_eq_one hz] at heq
  have h2 : ((2 : ℕ) : ZMod p) = 1 := by push_cast; linear_combination heq
  have : ((1 : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) := by rw [h2]; simp
  rw [ZMod.natCast_eq_natCast_iff' ] at this
  rw [Nat.mod_eq_of_lt (by omega : 1 < p), Nat.mod_eq_of_lt (by omega : 2 < p)] at this
  omega
