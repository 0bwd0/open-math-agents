import OMAStatements.S_mo_390251

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390251.main) := by
  intro h
  have minus : ¬ IsUnit (X - 1 : ℚ[X]) := by simpa using not_isUnit_X_sub_C (1 : ℚ)
  have plus : ¬ IsUnit (X + 1 : ℚ[X]) := by simpa using not_isUnit_X_add_C (1 : ℚ)
  have irr := h _ ⟨X - 1, X + 1, minus, plus, rfl⟩
  have factors := irr.isUnit_or_isUnit (a := X) (b := X) (by ring)
  exact factors.elim not_isUnit_X not_isUnit_X
