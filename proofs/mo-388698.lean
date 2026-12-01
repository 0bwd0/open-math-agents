import OMAStatements.S_mo_388698
import Mathlib
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_388698

theorem OMA.solution : type_of% @OMA.S_mo_388698.main := by
  intro S G _ _ X
  let F (ρ : G →* Aut X) : SchemeAction G X :=
    ⟨Limits.Sigma.desc (fun g => (ρ g).hom), by
       constructor
       · rw [Limits.Sigma.ι_desc, map_one]; rfl
       · intro g h
         simp only [Limits.Sigma.ι_desc, map_mul]
         rfl⟩
  let r (a : SchemeAction G X) (g : G) := Limits.Sigma.ι (fun _ : G => X) g ≫ a.1
  let iso (a : SchemeAction G X) (g : G) : Aut X :=
    { hom := r a g
      inv := r a g⁻¹
      hom_inv_id := by rw [← a.2.2 g⁻¹ g, inv_mul_cancel, a.2.1]
      inv_hom_id := by rw [← a.2.2 g g⁻¹, mul_inv_cancel, a.2.1] }
  let R (a : SchemeAction G X) : G →* Aut X :=
    { toFun := iso a
      map_one' := Aut.ext a.2.1
      map_mul' := fun g h => Aut.ext (a.2.2 g h) }
  have hF (ρ : G →* Aut X) (g : G) : r (F ρ) g = (ρ g).hom := Limits.Sigma.ι_desc _ _
  refine ⟨⟨F, R, ?_, ?_⟩, hF⟩
  · intro ρ
    exact MonoidHom.ext (fun g => Aut.ext (hF ρ g))
  · intro a
    exact Subtype.ext (Limits.Sigma.hom_ext _ _ (hF (R a)))
