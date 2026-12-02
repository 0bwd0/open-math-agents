import OMAStatements.S_mo_495186
import Mathlib

namespace OMA.Aux495186

theorem aux (a b c : ℕ) (h : OMA.S_mo_495186.Good a b c) (ha : a ≤ 6) :
    a = 6 ∧ b = 25 ∧ c = 29 := by
  obtain ⟨ha0, hb0, hc0, hlt, hsq, heq⟩ := h
  have hbc : b < c := by
    by_contra hcb
    have hcb' : c ≤ b := Nat.le_of_not_lt hcb
    have h2 := Nat.pow_le_pow_left hcb' 2
    exact Nat.not_lt.mpr (Nat.le_add_left (b ^ 2) (a ^ 2)) (lt_of_lt_of_le hsq h2)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hbc
  have hk : k + 1 < a := by omega
  have hk4 : k ≤ 4 := by omega
  push_cast at heq
  interval_cases a <;> interval_cases k <;> first
    | omega
    | (push_cast at heq
       have hb : b ≤ 40 := by
        by_contra hcon
        have hcon' : 41 ≤ b := by omega
        have hb' : (41:ℤ) ≤ (b:ℤ) := by exact_mod_cast hcon'
        nlinarith [heq, hb', mul_self_nonneg ((b:ℤ) - 41)]
       interval_cases b <;> first
        | omega
        | (norm_num at heq))

end OMA.Aux495186

theorem OMA.solution : type_of% @OMA.S_mo_495186.main := by
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_495186.Good
    norm_num
  · intro a b c h
    by_contra hlt
    have h6 := OMA.Aux495186.aux a b c h (by omega)
    omega
  · intro b c h
    have h6 := OMA.Aux495186.aux 6 b c h (le_refl 6)
    exact ⟨h6.2.1, h6.2.2⟩
