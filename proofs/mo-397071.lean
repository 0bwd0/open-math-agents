import OMAStatements.S_mo_397071

open OMA.S_mo_397071

private lemma isFiniteLength_of_nilpotent_smul {A M : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hnil : ∃ e : ℕ, ∀ r ∈ (IsLocalRing.maximalIdeal A) ^ e, ∀ m : M, r • m = 0) :
    IsFiniteLength A M := by
  obtain ⟨e, he⟩ := hnil
  set I : Ideal A := (IsLocalRing.maximalIdeal A) ^ e
  by_cases hI : I = ⊤
  · have h1 : (1 : A) ∈ I := hI ▸ Submodule.mem_top
    have : Subsingleton M := ⟨fun x y => by
      have hx := he 1 h1 x
      have hy := he 1 h1 y
      simp only [one_smul] at hx hy
      rw [hx, hy]⟩
    exact .of_subsingleton
  · have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
    have : IsLocalRing (A ⧸ I) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have : IsLocalHom (Ideal.Quotient.mk I) :=
      IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have : IsNoetherianRing (A ⧸ I) := Ideal.Quotient.isNoetherianRing I
    have hmax : IsLocalRing.maximalIdeal (A ⧸ I) =
        (IsLocalRing.maximalIdeal A).map (Ideal.Quotient.mk I) := by
      ext x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp [sup_eq_left.mpr (IsLocalRing.le_maximalIdeal hI)]
    have hnil_max : IsNilpotent (IsLocalRing.maximalIdeal (A ⧸ I)) := by
      refine ⟨e, ?_⟩
      rw [hmax, ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    have : IsArtinianRing (A ⧸ I) :=
      (isArtinianRing_iff_isNilpotent_maximalIdeal (A ⧸ I)).mpr hnil_max
    have hTorsion : Module.IsTorsionBySet A M I := fun m ⟨r, hr⟩ => he r hr m
    let _ := hTorsion.module
    have : Module.Finite (A ⧸ I) M :=
      (hTorsion.semilinearMap.finite_iff_of_bijective Function.bijective_id).mp inferInstance
    have hArtB : IsArtinian (A ⧸ I) M := inferInstance
    have hArtA : IsArtinian A M :=
      (hTorsion.semilinearMap.isArtinian_iff_of_bijective Function.bijective_id).mpr hArtB
    exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, hArtA⟩

theorem OMA.solution : type_of% @OMA.S_mo_397071.main := by
  intro S A R M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnil
  have hM : IsFiniteLength A M := isFiniteLength_of_nilpotent_smul hnil
  rw [isFiniteLength_iff_isNoetherian_isArtinian] at hM
  have : IsNoetherian A M := hM.1
  have : IsArtinian A M := hM.2
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := S) (A := R)
  let ev : Derivation S R M →ₗ[A] (s → M) :=
    { toFun := fun D x => D x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev_inj : Function.Injective ev := by
    intro D₁ D₂ hD
    refine Derivation.ext_of_adjoin_eq_top (s : Set R) hs fun x hx => ?_
    exact congrFun hD ⟨x, hx⟩
  have hprod : IsFiniteLength A (s → M) :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  exact hprod.of_injective hev_inj
