import OMAStatements.S_mo_100776

-- Credit: @Oceanswave

/-!
# Proof of MathOverflow 100776

The fundamental theorem of algebra states that every nonconstant polynomial over `ℂ` (i.e., with
`0 < f.degree`) has a complex root. In Mathlib this is `Complex.exists_root`, proved via
Liouville's theorem applied to `z ↦ (f.eval z)⁻¹`.
-/

/-- Every complex polynomial of positive degree has a root in `ℂ`. -/
theorem OMA.solution : type_of% @OMA.S_mo_100776.main := by
  intro _ hf
  exact Complex.exists_root hf
