import OMAStatements.S_mo_334984

theorem OMA.solution : type_of% @OMA.S_mo_334984.main := by
  intro F _ _ E _ A _ _ _ κ n hn hdim f g
  constructor
  · change A.valuation (↑(f - g)) < 1 ↔ IsLocalRing.residue A f = IsLocalRing.residue A g
    rw [← A.valuation_lt_one_iff, ← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
  · constructor
    · intro h σ
      rw [h]
    · intro h
      let _ : Module.Finite F κ :=
        Module.finite_of_finrank_pos (by rw [hdim]; omega)
      let σ : κ →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
      exact σ.injective (h σ)
