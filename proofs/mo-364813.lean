import OMAStatements.S_mo_364813
import Mathlib
open scoped TensorProduct
open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_364813.main := by
  classical
  intro K G H A B C D _ _ _ _ _ _ _ _ _ _ _ r s p q van F eqv
  let b := Module.Free.chooseBasis K D
  let e := TensorProduct.equivFinsuppOfBasisRight (R := K) (M := C) b
  apply TensorProduct.ext'
  intro x y
  apply e.injective
  ext i
  let proj := (Finsupp.lapply i).comp e.toLinearMap
  let f := proj.comp (F.comp ((TensorProduct.mk K A B).flip y))
  have hf : f = 0 := van f (by
    intro g a
    have h := eqv g 1 (a ⊗ₜ[K] y)
    simp at h
    change proj (F (r g a ⊗ₜ[K] y)) = p g (proj (F (a ⊗ₜ[K] y)))
    rw [h]
    generalize F (a ⊗ₜ[K] y) = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [proj, e]
    | add u v hu hv => simp [hu, hv])
  exact DFunLike.congr_fun hf x
