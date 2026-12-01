import OMAStatements.S_mo_446351
import Mathlib

open OMA.S_mo_446351

private def sOrbitSetoid {S G : Type} [TopologicalSpace S] [TopologicalSpace G]
    (GStr : SGroup S G) {X : Type} [TopologicalSpace X] (projX : X → S)
    (act : SAction GStr X projX) : Setoid X where
  r x y := ∃ (g : G) (h : GStr.proj g = projX x), act.smul ⟨(g, x), h⟩ = y
  iseqv := {
    refl := fun x => ⟨GStr.one (projX x), GStr.proj_one (projX x), act.one_smul x⟩
    symm := by
      rintro x y ⟨g, h, rfl⟩
      refine ⟨GStr.inv g, (GStr.proj_inv g).trans (h.trans (act.proj_smul ⟨(g, x), h⟩).symm), ?_⟩
      have hmul := act.mul_smul (GStr.inv g) g x (GStr.proj_inv g) h
      rw [← hmul]
      have hinv := GStr.inv_mul_cancel g
      have h1 : GStr.proj (GStr.inv g) = GStr.proj g := GStr.proj_inv g
      have h2 : GStr.proj (GStr.mul ⟨(GStr.inv g, g), h1⟩) = projX x :=
        (GStr.proj_mul ⟨(GStr.inv g, g), h1⟩).trans ((GStr.proj_inv g).trans h)
      have h3 : (⟨(GStr.mul ⟨(GStr.inv g, g), h1⟩, x), h2⟩ :
          { p : G × X // GStr.proj p.1 = projX p.2 }) =
          ⟨(GStr.one (projX x), x), GStr.proj_one (projX x)⟩ := by
        ext1
        simp [hinv, h]
      rw [h3, act.one_smul]
    trans := by
      rintro x y z ⟨g₁, h₁, rfl⟩ ⟨g₂, h₂, rfl⟩
      have h12 : GStr.proj g₂ = GStr.proj g₁ :=
        h₂.trans ((act.proj_smul ⟨(g₁, x), h₁⟩).trans h₁.symm)
      refine ⟨GStr.mul ⟨(g₂, g₁), h12⟩, (GStr.proj_mul ⟨(g₂, g₁), h12⟩).trans (h12.trans h₁), ?_⟩
      exact act.mul_smul g₂ g₁ x h12 h₁
  }

theorem OMA.solution : type_of% @OMA.S_mo_446351.main := by
  refine ⟨?_, ?_⟩
  · intro S _ X _ projX hprojX G _ GStr act
    let s := sOrbitSetoid GStr projX act
    refine ⟨Quotient s, inferInstance, Quotient.mk s,
      Quotient.lift projX (fun x y ⟨g, h, hxy⟩ => by subst hxy; exact (act.proj_smul ⟨(g, x), h⟩).symm),
      ?_, ?_, ?_, ?_, ?_⟩
    · exact continuous_quotient_mk'
    · exact hprojX.quotient_lift _
    · rfl
    · intro p
      exact Quotient.sound (Setoid.symm ⟨p.1.1, p.2, rfl⟩)
    · intro Y _ projY _ f hf hfproj hfinv
      refine ⟨Quotient.lift f (fun x y ⟨g, h, hxy⟩ => by subst hxy; exact (hfinv ⟨(g, x), h⟩).symm),
        ⟨hf.quotient_lift _, ?_, rfl⟩, ?_⟩
      · funext z
        induction z using Quotient.inductionOn with
        | h x => exact congrFun hfproj x
      · intro fbar' ⟨_, _, hcomp⟩
        funext z
        induction z using Quotient.inductionOn with
        | h x => exact congrFun hcomp x
  · intro S Γ X _ _ _ _ _ _ _ _ _ _ hfree projX hprojX hproj Q _ q projQ hq
    rcases hq with ⟨hq_cont, hprojQ_cont, hprojQ_eq, hq_inv, hq_univ⟩
    have hq_smul : ∀ (γ : Γ) (x : X), q (γ • x) = q x := by
      intro γ x
      exact hq_inv ⟨((projX x, γ), x), rfl⟩
    let sOrb := MulAction.orbitRel Γ X
    let projOrb : MulAction.orbitRel.Quotient Γ X → S :=
      Quotient.lift projX (fun x y hxy => by
        change MulAction.orbitRel Γ X x y at hxy
        rw [MulAction.orbitRel_apply] at hxy
        rcases hxy with ⟨γ, rfl⟩
        exact hproj γ y)
    have hprojOrb_cont : Continuous projOrb := hprojX.quotient_lift _
    have hprojOrb_eq : projOrb ∘ Quotient.mk sOrb = projX := rfl
    have hmk_inv : ∀ p : { p : (S × Γ) × X // (constSGroup S Γ).proj p.1 = projX p.2 },
        Quotient.mk sOrb ((constSAction S Γ X projX hproj).smul p) = Quotient.mk sOrb p.1.2 := by
      intro p
      exact MulAction.orbitRel.Quotient.quotient_smul_eq
    obtain ⟨toOrb, ⟨htoOrb_cont, htoOrb_proj, htoOrb_comp⟩, _⟩ :=
      hq_univ (MulAction.orbitRel.Quotient Γ X) projOrb hprojOrb_cont
        (Quotient.mk sOrb) continuous_quotient_mk' hprojOrb_eq hmk_inv
    let fromOrb : MulAction.orbitRel.Quotient Γ X → Q :=
      Quotient.lift q (fun x y hxy => by
        change MulAction.orbitRel Γ X x y at hxy
        rw [MulAction.orbitRel_apply] at hxy
        rcases hxy with ⟨γ, rfl⟩
        exact hq_smul γ y)
    have hfromOrb_cont : Continuous fromOrb := hq_cont.quotient_lift _
    have hfromOrb_comp : fromOrb ∘ Quotient.mk sOrb = q := rfl
    have hfromOrb_proj : projQ ∘ fromOrb = projOrb := by
      funext z
      induction z using Quotient.inductionOn with
      | h x => exact congrFun hprojQ_eq x
    have h_left : Function.LeftInverse fromOrb toOrb := by
      have huniq := hq_univ Q projQ hprojQ_cont q hq_cont hprojQ_eq hq_inv
      have h1 : fromOrb ∘ toOrb = id := huniq.unique
        ⟨hfromOrb_cont.comp htoOrb_cont,
          by rw [← Function.comp_assoc, hfromOrb_proj, htoOrb_proj],
          by funext x; change fromOrb (toOrb (q x)) = q x; have hx := congrFun htoOrb_comp x; dsimp at hx; rw [hx]; rfl⟩
        ⟨continuous_id, rfl, rfl⟩
      exact congrFun h1
    have h_right : Function.RightInverse fromOrb toOrb := by
      intro z
      induction z using Quotient.inductionOn with
      | h x => exact congrFun htoOrb_comp x
    let e : MulAction.orbitRel.Quotient Γ X ≃ₜ Q :=
      { toFun := fromOrb
        invFun := toOrb
        left_inv := h_right
        right_inv := h_left
        continuous_toFun := hfromOrb_cont
        continuous_invFun := htoOrb_cont }
    have hcov_mk : IsCoveringMap (Quotient.mk sOrb) := by
      rw [isCoveringMap_iff_isCoveringMapOn_univ]
      have h := isCoveringMapOn_quotientMk_of_properlyDiscontinuousSMul (G := Γ) (E := X)
      have hstab : {e : X | MulAction.stabilizer Γ e = ⊥} = Set.univ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Subgroup.eq_bot_iff_forall]
        intro γ hγ
        exact hfree γ x hγ
      rw [hstab, Set.image_univ_of_surjective Quotient.mk_surjective] at h
      exact h
    have hcov_q : IsCoveringMap q := by
      have hq_eq : q = e ∘ Quotient.mk sOrb := rfl
      rw [hq_eq]
      exact hcov_mk.homeomorph_comp e
    refine ⟨?_, ?_⟩
    · intro γ x₀ h0
      exact hcov_q.exists_path_lifts γ x₀ h0.symm
    · intro A _ H f h0
      refine ⟨hcov_q.liftHomotopy H f (fun a => (h0 a).symm), ?_, ?_⟩
      · intro p
        exact congrFun (hcov_q.liftHomotopy_lifts H f (fun a => (h0 a).symm)) p
      · intro a
        exact hcov_q.liftHomotopy_zero H f (fun a => (h0 a).symm) a
