import OMAStatements.S_mo_87120
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_87120.main := by
  constructor
  · intro L _ J _ _ X Y
    apply le_antisymm
    · exact le_iInf fun i => sup_le_sup (iInf_le X.obj i) (iInf_le Y.obj i)
    · rw [iInf_sup_eq]
      apply le_iInf
      intro i
      rw [sup_iInf_eq]
      apply le_iInf
      intro j
      obtain ⟨k, f, g, -⟩ := IsCofilteredOrEmpty.cone_objs i j
      exact (iInf_le (fun a => X.obj a ⊔ Y.obj a) k).trans
        (sup_le_sup (leOfHom (X.map f)) (leOfHom (Y.map g)))
  · intro L _ J _ _ X Y
    apply le_antisymm
    · exact iSup_le fun i => inf_le_inf (le_iSup X.obj i) (le_iSup Y.obj i)
    · rw [iSup_inf_eq]
      apply iSup_le
      intro i
      rw [inf_iSup_eq]
      apply iSup_le
      intro j
      obtain ⟨k, f, g, -⟩ := IsFilteredOrEmpty.cocone_objs i j
      exact (inf_le_inf (leOfHom (X.map f)) (leOfHom (Y.map g))).trans
        (le_iSup (fun a => X.obj a ⊓ Y.obj a) k)
