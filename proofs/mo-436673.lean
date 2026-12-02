import OMAStatements.S_mo_436673
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_436673.main := by
  intro K _ _ Kbar _ _ _ _ E _ m hm b ρ hρ ζ hζ hw hsurj
  have : NeZero m := ⟨by omega⟩
  have hdet : ∀ g : Matrix.GeneralLinearGroup (Fin 2) (ZMod m),
      g ∈ OMA.S_mo_436673.SL2inGL m ↔ Matrix.det (g : Matrix (Fin 2) (Fin 2) (ZMod m)) = 1 := by
    intro g
    constructor
    · rintro ⟨A, rfl⟩
      simp [Matrix.SpecialLinearGroup.toGL]
    · intro h
      exact ⟨⟨(g : Matrix (Fin 2) (Fin 2) (ZMod m)), h⟩, Units.ext rfl⟩
  have hpow : ∀ d : ZMod m, ζ ^ d.val = ζ ↔ d = 1 := by
    intro d
    conv_lhs => rw [show ζ ^ d.val = ζ ↔ ζ ^ d.val = ζ ^ 1 by rw [pow_one]]
    have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, hζ.pow_eq_one⟩
    rw [hfin.pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val,
      Nat.cast_one]
  have hstab : ∀ σ : Kbar ≃ₐ[K] Kbar,
      σ ∈ Subgroup.comap ρ (OMA.S_mo_436673.SL2inGL m) ↔ σ ζ = ζ := by
    intro σ
    rw [Subgroup.mem_comap, hdet, hw, hpow]
  have hfix : Subgroup.comap ρ (OMA.S_mo_436673.SL2inGL m) =
      (IntermediateField.adjoin K {ζ}).fixingSubgroup := by
    ext σ
    rw [hstab, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h x hx
      have hle : IntermediateField.adjoin K {ζ} ≤
          IntermediateField.fixedField (MulAction.stabilizer (Kbar ≃ₐ[K] Kbar) ζ) := by
        rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
        intro τ hτ
        exact hτ
      exact (IntermediateField.mem_fixedField_iff _ _).1 (hle hx) σ h
    · intro h
      exact h ζ (IntermediateField.mem_adjoin_simple_self K ζ)
  rw [hfix, InfiniteGalois.fixedField_fixingSubgroup]
