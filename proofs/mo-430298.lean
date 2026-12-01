import OMAStatements.S_mo_430298
import Mathlib
open OMA.S_mo_430298
open scoped ComplexOrder
namespace OMA.S_mo_430298
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {K : Body V} {r : ℕ}
private def pack (F : R r (Aff K ℂ)) : Aff K (R r ℂ) where
  val n x := Matrix.of fun a b => Matrix.of fun i j => (F i j).val n x a b
  cont := by
    apply continuous_matrix
    intro a b
    apply continuous_matrix
    intro i j
    exact (continuous_apply b).comp ((continuous_apply a).comp (F i j).cont)
  preserve := by
    intro s n d g h x
    ext a b i j
    simpa [mix, Matrix.sum_apply, Matrix.smul_apply] using congrFun (congrFun ((F i j).preserve g h x) a) b
private def unpack (F : Aff K (R r ℂ)) : R r (Aff K ℂ) := Matrix.of fun i j => {
  val := fun n x => Matrix.of fun a b => F.val n x a b i j
  cont := by
    apply continuous_matrix
    intro a b
    exact (continuous_apply j).comp ((continuous_apply i).comp ((continuous_apply b).comp ((continuous_apply a).comp F.cont)))
  preserve := by
    intro s n d g h x
    ext a b
    simpa [mix, Matrix.sum_apply, Matrix.smul_apply] using congrFun (congrFun (congrFun (congrFun (F.preserve g h x) a) b) i) j }
end OMA.S_mo_430298
theorem OMA.solution : type_of% @OMA.S_mo_430298.main := by
  intro V _ _ _ _ _ _ _ _ _ K r hr
  let e : R r (Aff K ℂ) ≃ Aff K (R r ℂ) := {
    toFun := pack
    invFun := unpack
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  refine ⟨e, by intros; rfl, ?_⟩
  intro F
  constructor <;> intro h n x <;> exact (h n x).submatrix Prod.swap
