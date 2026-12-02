import OMAStatements.S_mo_420754

namespace ThinSVDProof
open OMA.S_mo_420754 Module InnerProductSpace
open scoped RealInnerProductSpace

private lemma factors {n m : ℕ} (T : Vec n →ₗ[ℝ] Vec m) (hT : Function.Injective T) :
    ∃ u s v, ThinSVD T u s v := by
  classical
  have hn : finrank ℝ (Vec n) = n := finrank_euclideanSpace_fin
  let u := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  let s (i : Fin n) := T.singularValues i
  have hp (i : Fin n) : 0 < s i :=
    T.injective_iff_forall_lt_finrank_singularValues_pos.mp hT i (by rw [hn]; exact i.isLt)
  let v (i : Fin n) := (s i)⁻¹ • T (u i)
  refine ⟨u,s,v, fun i j hij => T.singularValues_antitone hij, hp, ?_, ?_⟩
  · apply orthonormal_iff_ite.mpr
    intro i j
    have he : T.adjoint (T (u j)) = s j ^ 2 • u j := by
      rw [show s j^2 = _ from T.sq_singularValues_fin hn j]
      exact T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn j
    simp only [v, real_inner_smul_left, real_inner_smul_right, ← T.adjoint_inner_right, he,
      orthonormal_iff_ite.mp u.orthonormal]
    split_ifs with h
    · subst j
      field_simp [(hp i).ne']
    · ring
  · intro i
    dsimp only [v]
    rw [smul_smul, mul_inv_cancel₀ (hp i).ne', one_smul]

private lemma enough {n m k : ℕ} (T : Vec n →ₗ[ℝ] Vec m) (hT : Function.Injective T)
    (hnk : n ≤ k) :
    ∃ (q : Fin k → Vec n ⊕ Vec m) (u : OrthonormalBasis (Fin n) ℝ (Vec n)) (s : Fin n → ℝ) (v : Fin n → Vec m),
      ∀ B : Vec n →ₗ[ℝ] Vec m, Function.Injective B → (∀ j, Agrees T B (q j)) →
        ThinSVD B u s v := by
  classical
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let q (j : Fin k) : Vec n ⊕ Vec m := .inl (if hj : j.val < n then b ⟨j,hj⟩ else 0)
  obtain ⟨u,s,v,h⟩ := factors T hT
  refine ⟨q,u,s,v,fun B _ hq => ?_⟩
  have he : T = B := b.toBasis.ext fun i => by
    simpa [q, Agrees, i.isLt] using hq (i.castLE hnk)
  exact he ▸ h

private lemma necessary {n m k : ℕ} (T : Vec n →ₗ[ℝ] Vec m) (hT : Function.Injective T)
    (q : Fin k → Vec n ⊕ Vec m) (u : OrthonormalBasis (Fin n) ℝ (Vec n)) (s : Fin n → ℝ)
    (v : Fin n → Vec m)
    (h : ∀ B : Vec n →ₗ[ℝ] Vec m, Function.Injective B → (∀ j, Agrees T B (q j)) →
      ThinSVD B u s v) : n ≤ k := by
  classical
  let w (i : Fin k) := (q i).elim id (fun y => T.adjoint y)
  let K := Submodule.span ℝ (Set.range w)
  have hw (i : Fin k) : w i ∈ K := Submodule.subset_span ⟨i,rfl⟩
  let B := T.comp K.reflection.toLinearMap
  have hB : Function.Injective B := hT.comp K.reflection.injective
  have ha (i : Fin k) : Agrees T B (q i) := by
    cases hi : q i with
    | inl x =>
      have hx : x ∈ K := by simpa [w, hi] using hw i
      change T x = T (K.reflection x)
      rw [Submodule.reflection_mem_subspace_eq_self hx]
    | inr y =>
      have hy : T.adjoint y ∈ K := by simpa [w, hi] using hw i
      change _ = (T.comp K.reflection.toLinearMap).adjoint y
      rw [LinearMap.adjoint_comp, K.reflection.adjoint_toLinearMap_eq_symm,
        Submodule.reflection_symm, LinearMap.comp_apply]
      exact (Submodule.reflection_mem_subspace_eq_self hy).symm
  have h₁ := h T hT (fun j => by cases q j <;> rfl)
  have h₂ := h B hB ha
  have hTB : T = B := u.toBasis.ext fun i => (h₁.2.2.2 i).trans (h₂.2.2.2 i).symm
  have htop : K = ⊤ := top_unique fun x _ => by
    apply (Submodule.reflection_eq_self_iff x).mp
    exact hT (LinearMap.congr_fun hTB.symm x)
  simpa only [finrank_euclideanSpace_fin, Fintype.card_fin] using
    finrank_le_of_span_eq_top (v := w) htop

end ThinSVDProof

open OMA.S_mo_420754 ThinSVDProof in
theorem OMA.solution : type_of% @OMA.S_mo_420754.main := by
  intro n m _ _ T hT k
  exact ⟨fun ⟨q,u,s,v,h⟩ => necessary T hT q u s v h, enough T hT⟩
