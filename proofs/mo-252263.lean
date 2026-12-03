import OMAStatements.S_mo_252263

open OMA.S_mo_252263
open scoped TensorProduct

private lemma exists_algHom_of_split
    {k : Type*} {A : Type*} {K : Type*} [Field k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] [IsSimpleRing A]
    [Field K] [Algebra k K] [FiniteDimensional k K]
    (n : ℕ) (hA : Module.finrank k A = n ^ 2) (hK : Module.finrank k K = n)
    (e : (K ⊗[k] A) ≃ₐ[K] Matrix (Fin n) (Fin n) K) :
    Nonempty (K →ₐ[k] A) := by
  let ρ : A →ₐ[k] Module.End K (Fin n → K) :=
    ((e.restrictScalars k).trans (Matrix.toLinAlgEquiv'.restrictScalars k)).toAlgHom.comp
      Algebra.TensorProduct.includeRight
  let : Module A (Fin n → K) := Module.compHom (Fin n → K) ρ.toRingHom
  have : IsScalarTower k A (Fin n → K) := ⟨fun c a v => by
    change ρ (c • a) v = c • ρ a v
    simp⟩
  have : Module.Finite A (Fin n → K) :=
    Module.Finite.of_restrictScalars_finite k A (Fin n → K)
  have : IsArtinianRing A := isArtinian_of_tower k inferInstance
  obtain ⟨r, _, S, hS, ⟨eA⟩⟩ := (IsSimpleRing.isIsotypic A A).linearEquiv_fun
  have hV_type : IsIsotypicOfType A (Fin n → K) S := fun m hm => by
    obtain ⟨I, ⟨e1⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule A m
    have : IsSimpleModule A I := IsSimpleModule.congr e1.symm
    obtain ⟨e2⟩ := IsSimpleRing.isIsotypic A A S I
    exact ⟨e1.trans e2⟩
  obtain ⟨m, ⟨eV⟩⟩ := hV_type.linearEquiv_fun
  have hr_dim : Module.finrank k A = r * Module.finrank k S := by
    rw [(eA.restrictScalars k).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hm_dim : Module.finrank k (Fin n → K) = m * Module.finrank k S := by
    rw [(eV.restrictScalars k).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hV_dim : Module.finrank k (Fin n → K) = n ^ 2 := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hK, sq]
  have hS_pos : 0 < Module.finrank k S := by
    have : Nontrivial S := IsSimpleModule.nontrivial A S
    exact Module.finrank_pos
  have hmr : m = r := by
    apply Nat.eq_of_mul_eq_mul_right hS_pos
    rw [← hm_dim, ← hr_dim, hV_dim, hA]
  subst hmr
  let eVA : (Fin n → K) ≃ₗ[A] A := eV.trans eA.symm
  let φ : K →ₐ[k] Module.End A (Fin n → K) :=
    { toFun := fun x =>
        { toFun := fun v => x • v
          map_add' := fun u v => smul_add x u v
          map_smul' := fun a v => by
            change x • (ρ a v) = ρ a (x • v)
            exact ((ρ a).map_smul x v).symm }
      map_one' := by ext v i; simp
      map_mul' := fun x y => by ext v i; simp [mul_smul]
      map_zero' := by ext v i; simp
      map_add' := fun x y => by ext v i; simp [add_smul]
      commutes' := fun c => by
        ext v i
        change (algebraMap k K c) • v i = c • v i
        rw [algebraMap_smul] }
  let ψ : K →ₐ[k] Aᵐᵒᵖ :=
    ((AlgEquiv.moduleEndSelf k).symm.toAlgHom.comp (eVA.conjAlgEquiv k).toAlgHom).comp φ
  refine ⟨{
    toFun := fun x => (ψ x).unop
    map_one' := by simp
    map_mul' := fun x y => by
      have hxy : ψ (x * y) = ψ (y * x) := by rw [mul_comm]
      rw [hxy, map_mul, MulOpposite.unop_mul]
    map_zero' := by simp
    map_add' := fun x y => by simp
    commutes' := fun c => by simp }⟩

theorem OMA.solution : type_of% @OMA.S_mo_252263.main := by
  intro k A K _ _ _ _ _ _ _ _ _ _ _ n hA hK ⟨e⟩
  refine ⟨K, inferInstance, inferInstance, inferInstance, hK, inferInstance, inferInstance,
    exists_algHom_of_split n hA hK e, ⟨e⟩⟩
