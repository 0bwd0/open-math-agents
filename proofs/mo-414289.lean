import OMAStatements.S_mo_414289
import Mathlib
open scoped TensorProduct
open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_414289.main := by
  intro V W _ _ _ _ _ _ _ _ e
  let L : V ≃ₗ[ℚ] W := { e with map_smul' := map_rat_smul e }
  refine ⟨fun A _ _ => LinearEquiv.baseChange ℚ A V W L, ?_, ?_⟩
  · intro v
    rw [LinearEquiv.baseChange_tmul]
    rfl
  · intro A B _ _ _ _ f x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => simp [LinearEquiv.baseChange_tmul]
    | add x y hx hy => simp [hx, hy]
