import OMAStatements.S_mo_418785
import Mathlib

namespace OMA.W289_418785

open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}

/-- Coordinatewise reduction modulo the maximal ideal, as an `R`-linear map. -/
noncomputable def red : (Fin n → R) →ₗ[R] (Fin n → ResidueField R) :=
  LinearMap.pi (fun i => (Algebra.linearMap R (ResidueField R)).comp (LinearMap.proj i))

lemma red_apply (v : Fin n → R) : red v = fun i => residue R (v i) := rfl

lemma forward (L : Module.End R (Fin n → R)) (b : Module.Basis (Fin n) R (Fin n → R))
    (μ : Fin n → R) (h : ∀ i, L (b i) = μ i • b i) :
    Submodule.span (ResidueField R) (OMA.S_mo_418785.eigenvectorReductions L) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  obtain ⟨v, hv⟩ : ∃ v : Fin n → R, red v = w := by
    refine ⟨fun i => (residue_surjective (w i)).choose, ?_⟩
    funext i
    rw [red_apply]
    exact (residue_surjective (w i)).choose_spec
  have hmem : ∀ i, red (b i) ∈ OMA.S_mo_418785.eigenvectorReductions L :=
    fun i => ⟨μ i, b i, h i, rfl⟩
  have hsub : Submodule.span R (Set.range (fun i => red (b i))) ≤
      (Submodule.span (ResidueField R)
        (OMA.S_mo_418785.eigenvectorReductions L)).restrictScalars R := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span (hmem i)
  have hw : w ∈ Submodule.span R (Set.range (fun i => red (b i))) := by
    rw [← hv, ← b.sum_repr v, map_sum]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact hsub hw

lemma backward (L : Module.End R (Fin n → R))
    (hs : Submodule.span (ResidueField R) (OMA.S_mo_418785.eigenvectorReductions L) = ⊤) :
    ∃ (b : Module.Basis (Fin n) R (Fin n → R)) (μ : Fin n → R), ∀ i, L (b i) = μ i • b i := by
  set S := OMA.S_mo_418785.eigenvectorReductions L
  obtain ⟨T, hTS, hTspan, hTli⟩ := exists_linearIndependent (ResidueField R) S
  rw [hs] at hTspan
  let bT : Module.Basis T (ResidueField R) (Fin n → ResidueField R) :=
    Module.Basis.mk hTli (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hTspan])
  let eq : T ≃ Fin n := bT.indexEquiv (Pi.basisFun (ResidueField R) (Fin n))
  have hchoice : ∀ i : Fin n, ∃ (μ : R) (v : Fin n → R), L v = μ • v ∧
      (fun j => residue R (v j)) = ((eq.symm i : T) : Fin n → ResidueField R) :=
    fun i => hTS (eq.symm i).2
  choose μ v hL hred using hchoice
  have hredv : ∀ i, red (v i) = bT (eq.symm i) := by
    intro i
    rw [red_apply, hred i, Module.Basis.mk_apply]
  -- the reductions form a basis of k^n
  have hbasisk : LinearIndependent (ResidueField R) (fun i => red (v i)) ∧
      Submodule.span (ResidueField R) (Set.range (fun i => red (v i))) = ⊤ := by
    have : (fun i => red (v i)) = bT.reindex eq := by
      funext i
      rw [hredv, Module.Basis.reindex_apply]
    rw [this]
    exact ⟨(bT.reindex eq).linearIndependent, (bT.reindex eq).span_eq⟩
  have hdetk := ((Pi.basisFun (ResidueField R) (Fin n)).is_basis_iff_det).mp hbasisk
  have hmap : (residue R) ((Pi.basisFun R (Fin n)).det v) =
      (Pi.basisFun (ResidueField R) (Fin n)).det (fun i => red (v i)) := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
    congr 1
  have hdet : IsUnit ((Pi.basisFun R (Fin n)).det v) := by
    rw [← isUnit_map_iff (residue R), hmap]
    exact hdetk
  obtain ⟨hli, hsp⟩ := ((Pi.basisFun R (Fin n)).is_basis_iff_det).mpr hdet
  refine ⟨Module.Basis.mk hli hsp.ge, μ, fun i => ?_⟩
  rw [Module.Basis.mk_apply]
  exact hL i

end OMA.W289_418785

theorem OMA.solution : type_of% @OMA.S_mo_418785.main := by
  intro R _ _ _ n L
  constructor
  · rintro ⟨b, μ, h⟩
    exact OMA.W289_418785.forward L b μ h
  · intro hs
    exact OMA.W289_418785.backward L hs
