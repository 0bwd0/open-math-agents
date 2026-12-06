import OMAStatements.S_mo_447365
import Mathlib
open scoped TensorProduct
open OMA.S_mo_447365
noncomputable section
namespace Work
variable {G V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (ρV : Representation ℂ G V) (ρW : Representation ℂ G W)
abbrev A := Representation.IntertwiningMap (ρW.tprod ρV) (Representation.trivial ℂ G ℂ)
abbrev B := Representation.IntertwiningMap ρW (contragredient ρV).toRepresentation
lemma cancel (g : G) (v : V) : ρV g (ρV g⁻¹ v) = v := by
  rw [← Module.End.mul_apply, ← map_mul]
  simp
lemma invariant (f : A ρV ρW) (g : G) (w : W) (v : V) :
    f (ρW g w ⊗ₜ[ℂ] ρV g v) = f (w ⊗ₜ[ℂ] v) := by
  have h := congrArg (fun k : W ⊗[ℂ] V →ₗ[ℂ] ℂ => k (w ⊗ₜ[ℂ] v)) (f.isIntertwining' g)
  change f ((ρW.tprod ρV) g (w ⊗ₜ[ℂ] v)) = f (w ⊗ₜ[ℂ] v) at h
  have ht : (ρW.tprod ρV) g (w ⊗ₜ[ℂ] v) = ρW g w ⊗ₜ[ℂ] ρV g v := by
    simp [Representation.tprod]
  rw [ht] at h
  exact h
lemma transfer (f : A ρV ρW) (g : G) (w : W) (v : V) :
    f (ρW g w ⊗ₜ[ℂ] v) = f (w ⊗ₜ[ℂ] ρV g⁻¹ v) := by
  simpa only [cancel] using invariant ρV ρW f g w (ρV g⁻¹ v)
def cur (hW : IsSmooth ρW) (f : A ρV ρW) : B ρV ρW where
  toLinearMap := (TensorProduct.curry f.toLinearMap).codRestrict
    (contragredient ρV).toSubmodule (by
      intro w
      obtain ⟨H, hH⟩ := hW w
      refine ⟨H, ?_⟩
      intro g hg
      ext v
      change f (w ⊗ₜ[ℂ] ρV g⁻¹ v) = f (w ⊗ₜ[ℂ] v)
      rw [← transfer ρV ρW f g w v, hH g hg])
  isIntertwining' := by
    intro g
    ext w v
    change f (ρW g w ⊗ₜ[ℂ] v) = f (w ⊗ₜ[ℂ] ρV g⁻¹ v)
    exact transfer ρV ρW f g w v

def uncur (f : B ρV ρW) : A ρV ρW where
  toLinearMap := TensorProduct.lift ((contragredient ρV).toSubmodule.subtype.comp f.toLinearMap)
  isIntertwining' := by
    intro g
    ext w v
    change (f (ρW g w)).val (ρV g v) = (f w).val v
    have h := congrArg (fun k : W →ₗ[ℂ] (contragredient ρV).toSubmodule => k w) (f.isIntertwining' g)
    have hv := congrArg (fun k : (contragredient ρV).toSubmodule => k.val (ρV g v)) h
    change (f (ρW g w)).val (ρV g v) = (f w).val (ρV g⁻¹ (ρV g v)) at hv
    have hc : ρV g⁻¹ (ρV g v) = v := by
      simpa only [inv_inv] using cancel ρV g⁻¹ v
    rw [hc] at hv
    exact hv

def equivalence (hW : IsSmooth ρW) : A ρV ρW ≃ₗ[ℂ] B ρV ρW where
  toFun := cur ρV ρW hW
  invFun := uncur ρV ρW
  left_inv := by
    intro f
    ext w v
    rfl
  right_inv := by
    intro f
    ext w v
    rfl
  map_add' := by
    intro f k
    ext w v
    rfl
  map_smul' := by
    intro c f
    ext w v
    rfl
end Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447365.main) := by
  rintro ⟨G, iG, tG, itG, t2G, lcG, tdG, V, W, iV, mV, iW, mW, ρV, ρW, hV, hW, he⟩
  exact he.false (Work.equivalence ρV ρW hW)
