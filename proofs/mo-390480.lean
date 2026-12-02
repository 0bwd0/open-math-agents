import OMAStatements.S_mo_390480
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_390480.main := by
  intro p g hp hg n
  unfold OMA.S_mo_390480.a
  have hc : g.Coprime p := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hg))
  have h1 : g ^ (p - 1) ≡ 1 [MOD p] := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  have h2 : g ^ (n + (p - 1)) % p = g ^ n % p := by
    rw [pow_add]
    have := Nat.ModEq.mul_left (g ^ n) h1
    rw [mul_one] at this
    exact this
  rw [h2]
