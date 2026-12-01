import OMAStatements.S_mo_106442
import Mathlib

open CategoryTheory CategoryTheory.MonoidalCategory OMA.S_mo_106442

theorem OMA.solution : type_of% @OMA.S_mo_106442.main := by
  intro C instC instM
  constructor
  · intro X γ _
    constructor
    · intro h a
      have e := h X (Iso.refl X) a
      simpa [transported] using e.symm
    · intro h Y f g
      let a : X ≅ X := f ≪≫ g.symm
      have ha := h a
      have he := congrArg (fun k => (tensorIso g g).inv ≫ k ≫ (tensorIso g g).hom) ha
      simpa [a, transported, Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc] using he
  · let s := Equiv.swap (0 : Fin 3) 1
    let r : (Fin 3 × Fin 3) ≃ (Fin 3 × Fin 3) :=
      { toFun := fun p => (s p.2, p.1)
        invFun := fun p => (p.2, s.symm p.1)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    refine ⟨Fin 3, r.toIso, ?_, ?_⟩
    · apply ConcreteCategory.hom_ext
      intro p
      rfl
    · intro h
      let a := (Equiv.swap (1 : Fin 3) 2).toIso
      have he := h (Fin 3) (Iso.refl _) a
      have hv := congrArg (fun k : Fin 3 ⊗ Fin 3 ⟶ Fin 3 ⊗ Fin 3 => k ((0 : Fin 3), (0 : Fin 3))) he
      change ((1 : Fin 3), (0 : Fin 3)) = ((2 : Fin 3), (0 : Fin 3)) at hv
      revert hv
      decide
