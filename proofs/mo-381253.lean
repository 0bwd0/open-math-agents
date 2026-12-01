import OMAStatements.S_mo_381253
import Mathlib

open OMA.S_mo_381253 Matrix

private theorem boundedDims (n : ℕ) (s : Bool) : BddAbove (dimensions n s) := by
  refine ⟨Module.finrank ℝ (Matrix (Fin n) (Fin n) ℝ), ?_⟩
  rintro d ⟨W, rfl, -⟩
  exact Submodule.finrank_le W

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private noncomputable def dbl {n} (W : Submodule ℝ (Mat n)) :
    (W × ℝ) →ₗ[ℝ] Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ where
  toFun p := fromBlocks p.1.val ((-p.2) • 1) (p.2 • 1) p.1.val
  map_add' p q := by simp [fromBlocks_add, add_smul, add_comm]
  map_smul' c p := by simp [fromBlocks_smul, smul_smul]

private theorem dbl_unit {n} (W : Submodule ℝ (Mat n)) (A : W) (t : ℝ)
    (hA : A.val.IsSymm) (hu : A.val ≠ 0 → IsUnit A.val) (hp : (A,t) ≠ 0) :
    IsUnit (dbl W (A,t)) := by
  apply mulVec_injective_iff_isUnit.mp
  change Function.Injective (dbl W (A,t)).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply ker_mulVecLin_eq_bot_iff.mpr
  intro v hv
  let x := v ∘ Sum.inl
  let y := v ∘ Sum.inr
  change (fromBlocks A.val ((-t) • 1) (t • 1) A.val).mulVec v = 0 at hv
  rw [fromBlocks_mulVec] at hv
  simp only [smul_mulVec, one_mulVec] at hv
  have hx : A.val.mulVec x + (-t) • y = 0 := by
    funext i
    simpa [x,y] using congrFun hv (Sum.inl i)
  have hy : t • x + A.val.mulVec y = 0 := by
    funext i
    simpa [x,y] using congrFun hv (Sum.inr i)
  have hz : x = 0 ∧ y = 0 := by
    by_cases ht : t = 0
    · subst t
      have hne : A.val ≠ 0 := fun h => hp (Prod.ext (Subtype.ext h) rfl)
      have hi := mulVec_injective_of_isUnit (hu hne)
      constructor
      · apply hi; simpa using hx
      · apply hi; simpa using hy
    · have hcross : y ⬝ᵥ A.val.mulVec x = x ⬝ᵥ A.val.mulVec y := by
        rw [dotProduct_mulVec, ← hA.eq, vecMul_transpose, dotProduct_comm, hA.eq]
      have he := congrArg (fun w => y ⬝ᵥ w) hx
      have hf := congrArg (fun w => x ⬝ᵥ w) hy
      simp only [dotProduct_add, dotProduct_zero, dotProduct_smul, smul_eq_mul] at he hf
      have hsum : t * (x ⬝ᵥ x + y ⬝ᵥ y) = 0 := by linarith [hcross]
      have hs := (mul_eq_zero.mp hsum).resolve_left ht
      have pos (z : Fin n → ℝ) : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg (fun i _ => mul_self_nonneg (z i))
      exact ⟨dotProduct_self_eq_zero.mp (by linarith [pos x,pos y]), dotProduct_self_eq_zero.mp (by linarith [pos x,pos y])⟩
  funext i
  cases i with
  | inl i => exact congrFun hz.1 i
  | inr i => exact congrFun hz.2 i

theorem OMA.solution : type_of% @OMA.S_mo_381253.main := by
  classical
  intro n hn
  have hnon : (dimensions n true).Nonempty := by
    refine ⟨_, ⊥, rfl, ?_, ?_⟩
    · simp
    · simp
  obtain ⟨W, hw, hu, hs⟩ := Nat.sSup_mem hnon (boundedDims n true)
  let E := reindexAlgEquiv ℝ ℝ (finSumFinEquiv (m := n) (n := n))
  let F := E.toLinearMap.comp (dbl W)
  have hunit (p : W × ℝ) (h : p ≠ 0) : IsUnit (F p) :=
    (dbl_unit W p.1 p.2 (hs rfl _ p.1.property) (hu _ p.1.property) h).map E.toMonoidHom
  haveI : NeZero (n+n) := ⟨by omega⟩
  have hi : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro p hp
    by_contra h
    exact (hunit p h).ne_zero hp
  apply le_csSup (boundedDims (n+n) false)
  refine ⟨F.range, ?_, ?_, by simp⟩
  · rw [LinearMap.finrank_range_of_inj hi, Module.finrank_prod, hw]
    simp [rhoH]
  · rintro B ⟨p,rfl⟩ h
    exact hunit p (fun hp => h (hp ▸ F.map_zero))
