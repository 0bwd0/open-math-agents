import OMAStatements.S_mo_132154
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_132154.main := by
  intro K _ V W _ _ _ _ _ _
  refine ⟨(TensorProduct.congr (Module.evalEquiv K V) (Module.evalEquiv K W)).trans
    (dualTensorHomEquiv K (Module.Dual K V) (Module.Dual K (Module.Dual K W))), ?_⟩
  intro v w f g
  simp [dualTensorHomEquiv, dualTensorHomEquivOfBasis_apply]
