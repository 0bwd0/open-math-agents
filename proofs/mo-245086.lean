import OMAStatements.S_mo_245086
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_245086.main := by
  intro A K L _ _ _ _ _ _ _ _ _ _ _ _
  classical
  let B := integralClosure A L
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).2 ((IsScalarTower.algebraMap_eq A K L) ▸ ((algebraMap K L).injective.comp (IsFractionRing.injective A K)))
  have : Module.Free A B := by infer_instance
  have : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension K L
  let b := Module.Free.chooseBasis A B
  have h := IsFractionRing.finrank_eq A K B L
  exact ⟨b.reindex (Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis b).symm.trans h.symm))⟩
