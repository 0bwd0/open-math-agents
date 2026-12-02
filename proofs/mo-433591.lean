import OMAStatements.S_mo_433591

theorem OMA.solution : type_of% @OMA.S_mo_433591.main := by
  intro n
  simp only
  refine ⟨by simp, fun i => by push_cast; rfl, ?_⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h => ?_, by simp [ZMod.card]⟩
  have h2 := congrArg ZMod.val h
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h2
  exact Fin.ext h2
