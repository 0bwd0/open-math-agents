import OMAStatements.S_mo_428193
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_428193.main := by
  classical
  intro G V _ _ _ ρ h
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  have hcomp : ComplementedLattice (Submodule (MonoidAlgebra ℂ G) ρ.asModule) := ⟨fun N => by
    obtain ⟨W', hW'⟩ := h (e.symm N)
    refine ⟨e W', ?_⟩
    rw [← e.apply_symm_apply N]
    exact ⟨disjoint_iff.mpr (by rw [← map_inf, hW'.inf_eq_bot, map_bot]),
      codisjoint_iff.mpr (by rw [← map_sup, hW'.sup_eq_top, map_top])⟩⟩
  have : IsSemisimpleModule (MonoidAlgebra ℂ G) ρ.asModule := ⟨⟩
  obtain ⟨s, hs_indep, hs_top, hs_simple⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top
      (R := MonoidAlgebra ℂ G) (M := ρ.asModule)
  refine ⟨e.symm '' s, ?_, ?_⟩
  · apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · rintro ⟨W, m, hm, hW⟩
      subst hW
      rw [Submodule.disjoint_def]
      intro x hx₁ hx₂
      have hle : (⨆ (j : ↥(e.symm '' s)) (_ : j ≠ ⟨e.symm m, ⟨m, hm, rfl⟩⟩), j.1.toSubmodule) ≤
          (sSup (s \ {m})).restrictScalars ℂ := by
        refine iSup₂_le fun ⟨W', m', hm', hW'⟩ hne => ?_
        subst hW'
        have hmne : m' ≠ m := fun heq => hne (Subtype.ext (by subst heq; rfl))
        intro y hy
        exact (le_sSup (⟨hm', hmne⟩ : m' ∈ s \ {m}) : m' ≤ sSup (s \ {m})) hy
      have hx₂' : x ∈ sSup (s \ {m}) := hle hx₂
      exact Submodule.disjoint_def.mp
        (hs_indep.disjoint_sSup hm (y := s \ {m}) Set.sdiff_subset (fun hmem => hmem.2 rfl))
        x hx₁ hx₂'
    · rw [eq_top_iff]
      intro v _
      have hv : v ∈ (⊤ : Submodule (MonoidAlgebra ℂ G) ρ.asModule) := trivial
      rw [← hs_top] at hv
      have h_eq : (⨆ m : s, (m.1.restrictScalars ℂ : Submodule ℂ V)) =
          ⨆ W : e.symm '' s, W.1.toSubmodule := by
        apply le_antisymm
        · refine iSup_le fun ⟨m, hm⟩ => ?_
          refine le_iSup_of_le ⟨e.symm m, ⟨m, hm, rfl⟩⟩ ?_
          intro x hx
          exact hx
        · refine iSup_le fun ⟨W, m, hm, hW⟩ => ?_
          subst hW
          refine le_iSup_of_le ⟨m, hm⟩ ?_
          intro x hx
          exact hx
      rw [← h_eq, ← Submodule.restrictScalars_iSup]
      have hs_eq : (⨆ m : s, m.1) = sSup s := by
        rw [sSup_eq_iSup]
        simp [iSup_subtype]
      rw [hs_eq]
      exact hv
  · rintro W ⟨m, hm, rfl⟩
    rw [Representation.irreducible_iff_isSimpleModule_asModule]
    have : IsSimpleModule (MonoidAlgebra ℂ G) m := hs_simple m hm
    let φ : (e.symm m).toRepresentation.asModule ≃ₗ[MonoidAlgebra ℂ G] m :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun r x => by
          ext
          change ((r • x : (e.symm m).toRepresentation.asModule).1 : V) =
            ((r • ρ.asModuleEquiv.symm x.1 : ρ.asModule) : V)
          induction r using MonoidAlgebra.induction_linear with
          | zero => rfl
          | add a b ha hb =>
            rw [add_smul, add_smul]
            exact congrArg₂ (· + ·) ha hb
          | single g c =>
            have h1 := Representation.asModuleEquiv_map_smul (e.symm m).toRepresentation
              (MonoidAlgebra.single g c) x
            have h2 := Representation.asModuleEquiv_map_smul ρ
              (MonoidAlgebra.single g c) (ρ.asModuleEquiv.symm x.1)
            change ((e.symm m).toRepresentation.asModuleEquiv
              (MonoidAlgebra.single g c • x)).1 =
              ρ.asModuleEquiv (MonoidAlgebra.single g c • ρ.asModuleEquiv.symm x.1)
            rw [h1, h2]
            simp [Representation.asAlgebraHom_single]
            rfl }
    exact (LinearEquiv.isSimpleModule_iff φ).mpr inferInstance
