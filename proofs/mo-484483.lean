import OMAStatements.S_mo_484483
import Mathlib

open OMA.S_mo_484483

private lemma mapEquiv_ι {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (g : V ≃ₗ[K] V) (v : V) :
    mapEquiv g (TensorAlgebra.ι K v) = TensorAlgebra.ι K (g v) := by
  simp [mapEquiv]

private lemma mapEquiv_grading {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (g : V ≃ₗ[K] V) (n : ℕ) :
    (grading K V n).map (mapEquiv g).toLinearMap = grading K V n := by
  have h1 : (LinearMap.range (TensorAlgebra.ι K : V →ₗ[K] TensorAlgebra K V)).map
      (mapEquiv g).toLinearMap = LinearMap.range (TensorAlgebra.ι K : V →ₗ[K] TensorAlgebra K V) := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_range, AlgEquiv.toLinearMap_apply]
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨g v, (mapEquiv_ι g v).symm⟩
    · rintro ⟨v, rfl⟩
      refine ⟨TensorAlgebra.ι K (g.symm v), ⟨g.symm v, rfl⟩, ?_⟩
      rw [mapEquiv_ι, g.apply_symm_apply]
  change Submodule.mapHom (mapEquiv g).toAlgHom (LinearMap.range (TensorAlgebra.ι K : V →ₗ[K] TensorAlgebra K V) ^ n) = _
  rw [map_pow]
  exact congrArg (· ^ n) h1

private lemma backward_dir {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {I₁ I₂ : Ideal (TensorAlgebra K V)} [I₁.IsTwoSided] [I₂.IsTwoSided]
    (g : V ≃ₗ[K] V)
    (hI : I₂ = I₁.map (mapEquiv g : TensorAlgebra K V →+* TensorAlgebra K V)) :
    ∃ φ : (TensorAlgebra K V ⧸ I₁) ≃ₐ[K] (TensorAlgebra K V ⧸ I₂),
      ∀ n : ℕ,
        ((grading K V n).map (Ideal.Quotient.mkₐ K I₁).toLinearMap).map φ.toLinearMap =
          (grading K V n).map (Ideal.Quotient.mkₐ K I₂).toLinearMap := by
  have h12 : ∀ a ∈ I₁, (Ideal.Quotient.mkₐ K I₂).comp (mapEquiv g).toAlgHom a = 0 := by
    intro a ha
    change Ideal.Quotient.mkₐ K I₂ (mapEquiv g a) = 0
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, hI]
    exact Ideal.mem_map_of_mem _ ha
  have h21 : ∀ a ∈ I₂, (Ideal.Quotient.mkₐ K I₁).comp (mapEquiv g).symm.toAlgHom a = 0 := by
    intro a ha
    have ha' : (mapEquiv g).symm a ∈ I₁ := by
      rw [hI] at ha
      have hle : I₁.map (mapEquiv g : TensorAlgebra K V →+* TensorAlgebra K V) ≤
          I₁.comap ((mapEquiv g).symm : TensorAlgebra K V →+* TensorAlgebra K V) :=
        Ideal.map_le_iff_le_comap.mpr (fun x hx => by
          change (mapEquiv g).symm (mapEquiv g x) ∈ I₁
          simpa using hx)
      exact hle ha
    change Ideal.Quotient.mkₐ K I₁ ((mapEquiv g).symm a) = 0
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact ha'
  let f12 := Ideal.Quotient.liftₐ I₁ ((Ideal.Quotient.mkₐ K I₂).comp (mapEquiv g).toAlgHom) h12
  let f21 := Ideal.Quotient.liftₐ I₂ ((Ideal.Quotient.mkₐ K I₁).comp (mapEquiv g).symm.toAlgHom) h21
  let φ : (TensorAlgebra K V ⧸ I₁) ≃ₐ[K] (TensorAlgebra K V ⧸ I₂) :=
    AlgEquiv.ofAlgHom f12 f21
      (by
        ext x
        rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
        change Ideal.Quotient.mk I₂ (mapEquiv g ((mapEquiv g).symm a)) = Ideal.Quotient.mk I₂ a
        simp)
      (by
        ext x
        rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
        change Ideal.Quotient.mk I₁ ((mapEquiv g).symm (mapEquiv g a)) = Ideal.Quotient.mk I₁ a
        simp)
  refine ⟨φ, fun n => ?_⟩
  rw [← Submodule.map_comp]
  have hcomp : φ.toLinearMap.comp (Ideal.Quotient.mkₐ K I₁).toLinearMap =
      (Ideal.Quotient.mkₐ K I₂).toLinearMap.comp (mapEquiv g).toLinearMap := by
    ext x
    rfl
  rw [hcomp, Submodule.map_comp, mapEquiv_grading]

private lemma exists_linearEquiv_lifting {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {A₁ A₂ : Type*} [AddCommGroup A₁] [Module K A₁]
    [AddCommGroup A₂] [Module K A₂]
    (q₁ : V →ₗ[K] A₁) (q₂ : V →ₗ[K] A₂) (e : A₁ ≃ₗ[K] A₂)
    (hrange : (LinearMap.range q₁).map e.toLinearMap = LinearMap.range q₂) :
    ∃ g : V ≃ₗ[K] V, ∀ v : V, q₂ (g v) = e (q₁ v) := by
  let W₁ := LinearMap.ker q₁
  let W₂ := LinearMap.ker q₂
  obtain ⟨U₁, hU₁⟩ := Submodule.exists_isCompl W₁
  obtain ⟨U₂, hU₂⟩ := Submodule.exists_isCompl W₂
  let eR : LinearMap.range q₁ ≃ₗ[K] LinearMap.range q₂ :=
    (e.submoduleMap (LinearMap.range q₁)).trans (LinearEquiv.ofEq _ _ hrange)
  have hfinR : Module.finrank K (LinearMap.range q₁) = Module.finrank K (LinearMap.range q₂) :=
    eR.finrank_eq
  have hfinW : Module.finrank K W₁ = Module.finrank K W₂ := by
    change Module.finrank K (LinearMap.ker q₁) = Module.finrank K (LinearMap.ker q₂)
    have h1 := LinearMap.finrank_range_add_finrank_ker q₁
    have h2 := LinearMap.finrank_range_add_finrank_ker q₂
    omega
  let eW : W₁ ≃ₗ[K] W₂ := LinearEquiv.ofFinrankEq W₁ W₂ hfinW
  let q₁U : U₁ →ₗ[K] LinearMap.range q₁ :=
    LinearMap.codRestrict (LinearMap.range q₁) (q₁.comp U₁.subtype) (fun u => ⟨u.1, rfl⟩)
  let q₂U : U₂ →ₗ[K] LinearMap.range q₂ :=
    LinearMap.codRestrict (LinearMap.range q₂) (q₂.comp U₂.subtype) (fun u => ⟨u.1, rfl⟩)
  have hq₁U_bij : Function.Bijective q₁U := by
    constructor
    · intro a b hab
      have hsub : q₁ ((a : V) - (b : V)) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact congrArg Subtype.val hab
      have hmemW : (a : V) - (b : V) ∈ W₁ := hsub
      have hmemU : (a : V) - (b : V) ∈ U₁ := U₁.sub_mem a.2 b.2
      have hzero : (a : V) - (b : V) = 0 :=
        (Submodule.mem_bot K).mp (hU₁.disjoint.le_bot ⟨hmemW, hmemU⟩)
      exact Subtype.ext (sub_eq_zero.mp hzero)
    · rintro ⟨_, ⟨v, rfl⟩⟩
      obtain ⟨w, u, hwu, _⟩ := Submodule.existsUnique_add_of_isCompl hU₁ v
      refine ⟨u, Subtype.ext ?_⟩
      change q₁ u = q₁ v
      rw [← hwu, map_add, LinearMap.mem_ker.mp w.2, zero_add]
  have hq₂U_bij : Function.Bijective q₂U := by
    constructor
    · intro a b hab
      have hsub : q₂ ((a : V) - (b : V)) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact congrArg Subtype.val hab
      have hmemW : (a : V) - (b : V) ∈ W₂ := hsub
      have hmemU : (a : V) - (b : V) ∈ U₂ := U₂.sub_mem a.2 b.2
      have hzero : (a : V) - (b : V) = 0 :=
        (Submodule.mem_bot K).mp (hU₂.disjoint.le_bot ⟨hmemW, hmemU⟩)
      exact Subtype.ext (sub_eq_zero.mp hzero)
    · rintro ⟨_, ⟨v, rfl⟩⟩
      obtain ⟨w, u, hwu, _⟩ := Submodule.existsUnique_add_of_isCompl hU₂ v
      refine ⟨u, Subtype.ext ?_⟩
      change q₂ u = q₂ v
      rw [← hwu, map_add, LinearMap.mem_ker.mp w.2, zero_add]
  let eU₁ : U₁ ≃ₗ[K] LinearMap.range q₁ := LinearEquiv.ofBijective q₁U hq₁U_bij
  let eU₂ : U₂ ≃ₗ[K] LinearMap.range q₂ := LinearEquiv.ofBijective q₂U hq₂U_bij
  let eU : U₁ ≃ₗ[K] U₂ := eU₁.trans (eR.trans eU₂.symm)
  let g : V ≃ₗ[K] V :=
    (Submodule.prodEquivOfIsCompl W₁ U₁ hU₁).symm.trans
      ((eW.prodCongr eU).trans (Submodule.prodEquivOfIsCompl W₂ U₂ hU₂))
  refine ⟨g, fun v => ?_⟩
  obtain ⟨w, u, hwu, _⟩ := Submodule.existsUnique_add_of_isCompl hU₁ v
  rw [← hwu]
  have hg : g ((w : V) + (u : V)) = (eW w : V) + (eU u : V) := by
    have hpair : (Submodule.prodEquivOfIsCompl W₁ U₁ hU₁) (w, u) = (w : V) + (u : V) :=
      Submodule.coe_prodEquivOfIsCompl' W₁ U₁ hU₁ (w, u)
    rw [← hpair]
    simp [g, Submodule.coe_prodEquivOfIsCompl']
  rw [hg, map_add, map_add, map_add]
  have hw1 : q₁ w = 0 := LinearMap.mem_ker.mp w.2
  have hw2 : q₂ (eW w) = 0 := LinearMap.mem_ker.mp (eW w).2
  have hu : q₂ (eU u) = e (q₁ u) := by
    have happly : (eU₂ (eU u) : A₂) = (eR (eU₁ u) : A₂) := by
      simp [eU]
    exact happly
  rw [hw1, hw2, map_zero, zero_add, zero_add, hu]

private lemma forward_dir {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {I₁ I₂ : Ideal (TensorAlgebra K V)} [I₁.IsTwoSided] [I₂.IsTwoSided]
    (φ : (TensorAlgebra K V ⧸ I₁) ≃ₐ[K] (TensorAlgebra K V ⧸ I₂))
    (hφ : ∀ n : ℕ,
      ((grading K V n).map (Ideal.Quotient.mkₐ K I₁).toLinearMap).map φ.toLinearMap =
        (grading K V n).map (Ideal.Quotient.mkₐ K I₂).toLinearMap) :
    ∃ g : V ≃ₗ[K] V,
      I₂ = I₁.map (mapEquiv g : TensorAlgebra K V →+* TensorAlgebra K V) := by
  let q₁ : V →ₗ[K] TensorAlgebra K V ⧸ I₁ :=
    (Ideal.Quotient.mkₐ K I₁).toLinearMap.comp (TensorAlgebra.ι K)
  let q₂ : V →ₗ[K] TensorAlgebra K V ⧸ I₂ :=
    (Ideal.Quotient.mkₐ K I₂).toLinearMap.comp (TensorAlgebra.ι K)
  have hrange : (LinearMap.range q₁).map φ.toLinearMap = LinearMap.range q₂ := by
    have h1 := hφ 1
    simpa [q₁, q₂, grading, LinearMap.range_comp] using h1
  obtain ⟨g, hg⟩ := exists_linearEquiv_lifting q₁ q₂ φ.toLinearEquiv hrange
  refine ⟨g, ?_⟩
  have hcomp : φ.toAlgHom.comp (Ideal.Quotient.mkₐ K I₁) =
      (Ideal.Quotient.mkₐ K I₂).comp (mapEquiv g).toAlgHom := by
    apply TensorAlgebra.hom_ext
    ext v
    have hv := hg v
    simpa [q₁, q₂, mapEquiv_ι] using hv.symm
  have hmem : ∀ x : TensorAlgebra K V, x ∈ I₁ ↔ mapEquiv g x ∈ I₂ := by
    intro x
    have hx : φ (Ideal.Quotient.mkₐ K I₁ x) = Ideal.Quotient.mkₐ K I₂ (mapEquiv g x) :=
      AlgHom.congr_fun hcomp x
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk K I₁,
        ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk K I₂, ← hx]
    exact ⟨fun h => by rw [h, map_zero], fun h => φ.injective (by rw [h, map_zero])⟩
  apply le_antisymm
  · intro y hy
    have hy' : (mapEquiv g).symm y ∈ I₁ := by
      rw [hmem, AlgEquiv.apply_symm_apply]
      exact hy
    have hmem_map := Ideal.mem_map_of_mem (mapEquiv g : TensorAlgebra K V →+* TensorAlgebra K V) hy'
    simpa using hmem_map
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact (hmem x).mp hx

theorem OMA.solution : type_of% @OMA.S_mo_484483.main := by
  intro K _ V _ _ _ I₁ I₂ _ _ _ _
  constructor
  · rintro ⟨φ, hφ⟩
    exact forward_dir φ hφ
  · rintro ⟨g, hI⟩
    exact backward_dir g hI
