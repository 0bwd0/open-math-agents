import OMAStatements.S_mo_448862
import Mathlib

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open scoped TensorProduct
open OMA.S_mo_448862

theorem OMA.solution : type_of% @OMA.S_mo_448862.main := by
  intro X resEquiv L hL m x
  let : Algebra (X.presheaf.stalk x) ℂ :=
    RingHom.toAlgebra ((resEquiv x).toRingHom.comp (X.residue x).hom)
  obtain ⟨U, hxU, e, he⟩ := hL x
  let O_x := X.presheaf.stalk x
  let L_x := TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) L.presheaf x
  let e_x : L_x := TopCat.Presheaf.germ (C := AddCommGrpCat.{0}) L.presheaf U x hxU e
  have hmul_bij : Function.Bijective (fun r : O_x => r • e_x) := by
    constructor
    · intro r₁ r₂ h
      dsimp only at h
      have hsub : (r₁ - r₂) • e_x = 0 := by
        rw [sub_smul, h, sub_self]
      obtain ⟨V, hVU, hxV, f, hf⟩ :=
        TopCat.Presheaf.exists_le_germ_eq X.presheaf (r₁ - r₂) hxU
      let eV : L.obj (op V) := L.map (homOfLE hVU).op e
      have hgerm_zero :
          TopCat.Presheaf.germ (C := AddCommGrpCat.{0}) L.presheaf V x hxV (f • eV) =
            TopCat.Presheaf.germ (C := AddCommGrpCat.{0}) L.presheaf V x hxV 0 := by
        refine (PresheafOfModules.germ_smul L x V hxV f eV).trans ?_
        rw [hf]
        have he_res :
            TopCat.Presheaf.germ (C := AddCommGrpCat.{0}) L.presheaf V x hxV eV = e_x :=
          TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{0}) L.presheaf (homOfLE hVU) x hxV e
        rw [he_res, hsub, map_zero]
      obtain ⟨W, hxW, iWV, iWV', hW⟩ :=
        TopCat.Presheaf.germ_eq (C := AddCommGrpCat.{0}) L.presheaf x hxV hxV _ _ hgerm_zero
      have hWU : W ≤ U := le_trans iWV.le hVU
      let eW : L.obj (op W) := L.map (homOfLE hWU).op e
      have hmap_eq :
          (X.presheaf.map iWV.op f) • eW = (0 : X.presheaf.obj (op W)) • eW := by
        let eW' : L.obj (op W) := L.presheaf.map iWV.op eV
        have h1 : (L.presheaf.map iWV.op (f • eV) : L.obj (op W)) =
            (X.presheaf.map iWV.op f) • eW' :=
          (L.map iWV.op).hom.map_smul f eV
        have h2 : eW' = eW := by
          have hc : (homOfLE hVU).op ≫ iWV.op = (homOfLE hWU).op := Subsingleton.elim _ _
          have hcomp := ConcreteCategory.congr_hom (L.presheaf.map_comp (homOfLE hVU).op iWV.op) e
          change (L.presheaf.map iWV.op) ((L.presheaf.map (homOfLE hVU).op) e) =
            (L.presheaf.map (homOfLE hWU).op) e
          rw [← hc]
          exact hcomp.symm
        have h3 : (L.presheaf.map iWV'.op 0 : L.obj (op W)) = 0 := map_zero _
        rw [zero_smul, ← h2, ← h1]
        exact hW.trans h3
      have hfW : X.presheaf.map iWV.op f = 0 := (he W hWU).1 hmap_eq
      have hr : r₁ - r₂ = 0 := by
        rw [← hf, ← TopCat.Presheaf.germ_res_apply X.presheaf iWV x hxW f, hfW, map_zero]
      exact sub_eq_zero.mp hr
    · intro t
      obtain ⟨V, hVU, hxV, s, hs⟩ :=
        TopCat.Presheaf.exists_le_germ_eq (C := AddCommGrpCat.{0}) L.presheaf t hxU
      let eV : L.obj (op V) := L.map (homOfLE hVU).op e
      obtain ⟨f, hf⟩ := (he V hVU).2 s
      dsimp only at hf
      refine ⟨X.presheaf.germ V x hxV f, ?_⟩
      dsimp only
      calc
        X.presheaf.germ V x hxV f • e_x
            = X.presheaf.germ V x hxV f •
                TopCat.Presheaf.germ (C := AddCommGrpCat.{0}) L.presheaf V x hxV eV := by
              congr 1
              exact (TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{0}) L.presheaf
                (homOfLE hVU) x hxV e).symm
        _ = TopCat.Presheaf.germ (C := AddCommGrpCat.{0}) L.presheaf V x hxV (f • eV) :=
            (PresheafOfModules.germ_smul L x V hxV f eV).symm
        _ = TopCat.Presheaf.germ (C := AddCommGrpCat.{0}) L.presheaf V x hxV s :=
            congrArg (TopCat.Presheaf.germ (C := AddCommGrpCat.{0}) L.presheaf V x hxV) hf
        _ = t := hs
  let α : O_x ≃ₗ[O_x] L_x :=
    LinearEquiv.ofBijective
      { toFun := fun r => r • e_x
        map_add' := fun r₁ r₂ => add_smul r₁ r₂ e_x
        map_smul' := fun r₁ r₂ => mul_smul r₁ r₂ e_x }
      hmul_bij
  let Φ : (ℂ ⊗[O_x] L_x) ≃ₗ[ℂ] ℂ :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ) α.symm).trans
      (TensorProduct.AlgebraTensorModule.rid O_x ℂ ℂ)
  have hΦ_apply : ∀ (c : ℂ) (r : O_x),
      Φ (c ⊗ₜ[O_x] (r • e_x)) = c * resEquiv x (X.residue x r) := by
    intro c r
    change (TensorProduct.AlgebraTensorModule.rid O_x ℂ ℂ)
      (c ⊗ₜ[O_x] α.symm (α r)) = c * resEquiv x (X.residue x r)
    rw [α.symm_apply_apply]
    change r • c = c * resEquiv x (X.residue x r)
    rw [Algebra.smul_def, mul_comm]
    rfl
  let c₀ : ℝ := m.norm U e ⟨x, hxU⟩
  have hc₀_nonneg : 0 ≤ c₀ := m.nonneg U e ⟨x, hxU⟩
  have hc₀_ne : c₀ ≠ 0 := m.ne_zero_of_localFrame U e he ⟨x, hxU⟩
  refine ⟨fun v => ‖Φ v‖ * c₀, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro V hxV s
      dsimp only
      let W : Opens X := U ⊓ V
      have hxW : x ∈ W := ⟨hxU, hxV⟩
      have hWU : W ≤ U := inf_le_left
      have hWV : W ≤ V := inf_le_right
      obtain ⟨f, hf⟩ := (he W hWU).2 (L.map (homOfLE hWV).op s)
      dsimp only at hf
      have hgerm_s :
          TopCat.Presheaf.germ (C := AddCommGrpCat.{0}) L.presheaf V x hxV s =
            X.presheaf.germ W x hxW f • e_x := by
        calc
          TopCat.Presheaf.germ (C := AddCommGrpCat.{0}) L.presheaf V x hxV s
              = TopCat.Presheaf.germ (C := AddCommGrpCat.{0}) L.presheaf W x hxW
                  (L.map (homOfLE hWV).op s) :=
            (TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{0}) L.presheaf
              (homOfLE hWV) x hxW s).symm
          _ = TopCat.Presheaf.germ (C := AddCommGrpCat.{0}) L.presheaf W x hxW
                (f • L.map (homOfLE hWU).op e) := by rw [← hf]
          _ = X.presheaf.germ W x hxW f •
                TopCat.Presheaf.germ (C := AddCommGrpCat.{0}) L.presheaf W x hxW
                  (L.map (homOfLE hWU).op e) :=
            PresheafOfModules.germ_smul L x W hxW f (L.map (homOfLE hWU).op e)
          _ = X.presheaf.germ W x hxW f • e_x := by
            congr 1
            exact TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{0}) L.presheaf
              (homOfLE hWU) x hxW e
      rw [hgerm_s, hΦ_apply, one_mul]
      have hnorm : m.norm V s ⟨x, hxV⟩ =
          ‖resEquiv x (X.evaluation ⟨x, hxW⟩ f)‖ * c₀ := by
        calc
          m.norm V s ⟨x, hxV⟩ = m.norm W (L.map (homOfLE hWV).op s) ⟨x, hxW⟩ :=
            (m.res hWV s ⟨x, hxW⟩).symm
          _ = m.norm W (f • L.map (homOfLE hWU).op e) ⟨x, hxW⟩ := by rw [← hf]
          _ = ‖resEquiv x (X.evaluation ⟨x, hxW⟩ f)‖ *
                m.norm W (L.map (homOfLE hWU).op e) ⟨x, hxW⟩ :=
            m.smul W f (L.map (homOfLE hWU).op e) ⟨x, hxW⟩
          _ = ‖resEquiv x (X.evaluation ⟨x, hxW⟩ f)‖ * c₀ := by
            rw [m.res hWU e ⟨x, hxW⟩]
      rw [hnorm]
      rfl
    · intro v
      exact mul_nonneg (norm_nonneg _) hc₀_nonneg
    · intro v
      dsimp only
      rw [mul_eq_zero]
      simp [hc₀_ne]
    · intro c v
      dsimp only
      rw [map_smul, norm_smul, mul_assoc]
    · intro v w
      dsimp only
      rw [map_add]
      calc
        ‖Φ v + Φ w‖ * c₀ ≤ (‖Φ v‖ + ‖Φ w‖) * c₀ :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) hc₀_nonneg
        _ = ‖Φ v‖ * c₀ + ‖Φ w‖ * c₀ := add_mul _ _ _
  · intro ν' hν'
    funext v
    obtain ⟨hcompat, -, -, -, -⟩ := hν'
    have hsurj : Function.Surjective (fun r : O_x => resEquiv x (X.residue x r)) :=
      (resEquiv x).surjective.comp (X.residue_surjective x)
    obtain ⟨r, hr⟩ := hsurj (Φ v)
    dsimp only at hr
    obtain ⟨W, hWU, hxW, f, hf⟩ := TopCat.Presheaf.exists_le_germ_eq X.presheaf r hxU
    let s : L.obj (op W) := f • L.map (homOfLE hWU).op e
    have hv : (1 : ℂ) ⊗ₜ[O_x] TopCat.Presheaf.germ (C := AddCommGrpCat.{0}) L.presheaf W x hxW s =
        v := by
      apply Φ.injective
      have hgerm_s :
          TopCat.Presheaf.germ (C := AddCommGrpCat.{0}) L.presheaf W x hxW s = r • e_x := by
        refine (PresheafOfModules.germ_smul L x W hxW f (L.map (homOfLE hWU).op e)).trans ?_
        rw [hf]
        congr 1
        exact TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{0}) L.presheaf
          (homOfLE hWU) x hxW e
      rw [hgerm_s, hΦ_apply, one_mul, hr]
    rw [← hv, hcompat W hxW s]
    have hnorm : m.norm W s ⟨x, hxW⟩ = ‖Φ v‖ * c₀ := by
      calc
        m.norm W s ⟨x, hxW⟩
            = ‖resEquiv x (X.evaluation ⟨x, hxW⟩ f)‖ *
                m.norm W (L.map (homOfLE hWU).op e) ⟨x, hxW⟩ :=
          m.smul W f (L.map (homOfLE hWU).op e) ⟨x, hxW⟩
        _ = ‖resEquiv x (X.residue x r)‖ * c₀ := by
          rw [m.res hWU e ⟨x, hxW⟩, ← hf]
          rfl
        _ = ‖Φ v‖ * c₀ := by rw [hr]
    rw [hnorm, hv]
