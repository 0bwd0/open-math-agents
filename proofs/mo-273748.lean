import OMAStatements.S_mo_273748

-- Credit: @Oceanswave

/-!
# Proof of MathOverflow 273748

Every finite abelian group is isomorphic to a finite direct sum of cyclic groups of prime-power
order `ZMod (pᵢ ^ eᵢ)`. This is the structure theorem for finite abelian groups in Mathlib,
`AddCommGroup.equiv_directSum_zmod_of_finite`.
-/

/-- Every finite abelian group decomposes as a finite direct sum of primary cyclic groups. -/
theorem OMA.solution : type_of% @OMA.S_mo_273748.main := by
  intro G _ _
  exact AddCommGroup.equiv_directSum_zmod_of_finite G
