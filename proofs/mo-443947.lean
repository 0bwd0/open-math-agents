import OMAStatements.S_mo_443947
import Mathlib
open CategoryTheory Limits OMA.S_mo_443947
theorem OMA.solution : type_of% @OMA.S_mo_443947.main := by
  intro I J _ _ f F j
  let A := f.op.ranAdjunction (Type _)
  let X : CostructuredArrow (res f) F := CostructuredArrow.mk (A.counit.app F)
  let h : IsTerminal X := IsTerminal.ofUniqueHom (fun a => CostructuredArrow.homMk (A.homEquiv a.left F a.hom) (by
    exact (A.homEquiv_counit a.left F ((A.homEquiv a.left F) a.hom)).symm.trans ((A.homEquiv a.left F).symm_apply_apply a.hom))) (by
      intro a m
      apply CostructuredArrow.hom_ext
      apply (A.homEquiv a.left F).symm.injective
      change (A.homEquiv a.left F).symm m.left = (A.homEquiv a.left F).symm ((A.homEquiv a.left F) a.hom)
      rw [Equiv.symm_apply_apply, A.homEquiv_counit]
      exact CostructuredArrow.w m)
  refine ⟨coconeOfDiagramTerminal h _, limit.cone _, f.op.ranObjObjIsoLimit F (.op j), ⟨colimitOfDiagramTerminal h _⟩, ⟨limit.isLimit _⟩, ?_⟩
  intro a b
  let m := h.from a
  change m.left.app _ ≫ (f.op.ranObjObjIsoLimit F _).hom ≫ limit.π _ b = _
  rw [Functor.ranObjObjIsoLimit_hom_π]
  change m.left.app _ ≫ X.left.map b.hom ≫ X.hom.app b.right = _
  calc
    _ = a.left.map b.hom ≫ m.left.app _ ≫ X.hom.app b.right := (m.left.naturality_assoc b.hom (X.hom.app b.right)).symm
    _ = _ := congrArg (fun k => a.left.map b.hom ≫ k) (NatTrans.congr_app (CostructuredArrow.w m) b.right)
