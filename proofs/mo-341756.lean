import OMAStatements.S_mo_341756
import Mathlib

namespace OMA.S_mo_341756.Aux

open scoped TensorProduct

theorem push_eval {O : Type*} {R : Type*} {S : Type*} [CommRing O] [CommRing R] [CommRing S]
    (h : O →+* R) (f : R →+* S) (x : O ⊗[ℤ] R) :
    OMA.S_mo_341756.evalAlg (f.comp h) (OMA.S_mo_341756.pushAlg O f x) =
      f (OMA.S_mo_341756.evalAlg h x) := by
  have : (OMA.S_mo_341756.evalAlg (f.comp h)).comp (OMA.S_mo_341756.pushAlg O f) =
      (OMA.S_mo_341756.overInt f).comp (OMA.S_mo_341756.evalAlg h) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp [OMA.S_mo_341756.evalAlg, OMA.S_mo_341756.pushAlg, OMA.S_mo_341756.overInt]
  exact congrArg (fun φ => φ x) this

theorem exists_g {F : Type*} [Field F] [NumberField F] [IsGalois ℚ F] (ι σ : F →ₐ[ℚ] ℝ) :
    ∃ g : F →+* F, ∀ x, ι (g x) = σ x := by
  let : Algebra F ℝ := ι.toRingHom.toAlgebra
  have : IsScalarTower ℚ F ℝ := IsScalarTower.of_algebraMap_eq (fun q => (ι.commutes q).symm)
  refine ⟨(σ.restrictNormal F).toRingHom, fun x => ?_⟩
  exact AlgHom.restrictNormal_commutes σ F x

end OMA.S_mo_341756.Aux

open OMA.S_mo_341756.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_341756.main := by
  intro F _ _ _ _ ι k _
  intro O
  classical
  have hg : ∀ σ : F →ₐ[ℚ] ℝ, ∃ g : F →+* F, ∀ x, ι (g x) = σ x := fun σ => exists_g ι σ
  choose g hg using hg
  have hint : ∀ σ (a : O), g σ (a : F) ∈ O := by
    intro σ a
    exact map_isIntegral_int (g σ) a.2
  let ψ : (F →ₐ[ℚ] ℝ) → (O →+* O) := fun σ =>
    ((g σ).comp O.val.toRingHom).codRestrict O (hint σ)
  have hψ : ∀ σ (a : O), ((ψ σ a : O) : F) = g σ a := fun σ a => rfl
  let : Fintype (F →ₐ[ℚ] ℝ) := Fintype.ofFinite _
  refine ⟨fun R _ i => ∏ σ, (Units.map
      (OMA.S_mo_341756.evalAlg (i.comp (ψ σ))).toRingHom.toMonoidHom) ^ (k σ), ?_, ?_⟩
  · intro R S _ _ i f x
    simp only [MonoidHom.finsetProd_apply, MonoidHom.zpow_apply, map_prod, map_zpow]
    refine Finset.prod_congr rfl (fun σ _ => ?_)
    congr 1
    apply Units.ext
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_eq_coe,
      MonoidHom.coe_coe, RingHom.coe_coe, AlgHom.coe_toRingHom]
    rw [RingHom.comp_assoc]
    exact push_eval _ _ _
  · intro R _ j x
    rw [finprod_eq_prod_of_fintype]
    simp only [MonoidHom.finsetProd_apply, MonoidHom.zpow_apply]
    refine Finset.prod_congr rfl (fun σ _ => ?_)
    have e : ((j.comp ι.toRingHom).comp O.val.toRingHom).comp (ψ σ) =
        (j.comp σ.toRingHom).comp O.val.toRingHom := by
      ext a
      simp [hψ, hg]
    rw [e]
