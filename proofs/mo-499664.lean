import OMAStatements.S_mo_499664
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_499664.main := by
  rintro p q hp hq ⟨e⟩
  have f := ((ZMod.AddAutEquivUnits p).symm.trans e).trans (ZMod.AddAutEquivUnits q)
  have h : Fintype.card (ZMod p)ˣ = Fintype.card (ZMod q)ˣ := Fintype.card_congr f.toEquiv
  rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, Nat.totient_prime hp.out, Nat.totient_prime hq.out] at h
  have hp' := hp.out.pos
  have hq' := hq.out.pos
  have : p = q := by omega
  subst q
  exact ⟨AddEquiv.refl _⟩
