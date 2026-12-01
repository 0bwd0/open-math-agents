import OMAStatements.S_mo_338208
import Mathlib
open OMA.S_mo_338208 Matrix
namespace OMA
variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}
private def rowLin (a : Vec K n) : Vec K n →ₗ[K] K where
  toFun x := a ⬝ᵥ x
  map_add' := dotProduct_add a
  map_smul' c x := dotProduct_smul c a x
private theorem step_spec (v : Fin n → Vec K n) (a x : Vec K n) :
    x ∈ Submodule.span K (Set.range (step v a)) ↔
    x ∈ Submodule.span K (Set.range v) ∧ a ⬝ᵥ x = 0 := by
  unfold step
  dsimp only
  split
  next h =>
    have hv : ∀ j, a ⬝ᵥ v j = 0 := by
      intro j
      have ht := List.find?_eq_none.mp h j (List.mem_finRange j)
      simpa using ht
    have hle : Submodule.span K (Set.range v) ≤ LinearMap.ker (rowLin a) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact hv j
    exact ⟨fun hx => ⟨hx, hle hx⟩, And.left⟩
  next p h =>
    have hp : a ⬝ᵥ v p ≠ 0 := by simpa using List.find?_some h
    let f := rowLin a
    let T : Vec K n →ₗ[K] Vec K n := LinearMap.id - f.smulRight ((a ⬝ᵥ v p)⁻¹ • v p)
    have hT (z : Vec K n) : T z = z - ((a ⬝ᵥ z) / (a ⬝ᵥ v p)) • v p := by
      simp [T, f, rowLin, smul_smul, div_eq_mul_inv]
    have he : (Set.range fun j => v j - ((a ⬝ᵥ v j) / (a ⬝ᵥ v p)) • v p) = T '' Set.range v := by
      ext y
      simp [Set.mem_image, hT]
    rw [he, ← Submodule.map_span]
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [hT]
      refine ⟨Submodule.sub_mem _ hz (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p,rfl⟩)), ?_⟩
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hp, sub_self]
    · rintro ⟨hx,ha⟩
      exact ⟨x,hx,by simp [hT, ha]⟩
private theorem fold_spec (rows : List (Vec K n)) (v : Fin n → Vec K n) (x : Vec K n) :
    x ∈ Submodule.span K (Set.range (rows.foldl step v)) ↔
    x ∈ Submodule.span K (Set.range v) ∧ ∀ a ∈ rows, a ⬝ᵥ x = 0 := by
  induction rows generalizing v with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, ih, step_spec, List.forall_mem_cons]; tauto
end OMA
open OMA in
theorem OMA.solution : type_of% @OMA.S_mo_338208.main := by
  intro K _ _ m n A
  ext x
  have hinit : x ∈ Submodule.span K (Set.range (fun j : Fin n => (Pi.single j (1 : K) : Vec K n))) := by
    have he : (fun j : Fin n => (Pi.single j (1 : K) : Vec K n)) =
        (Pi.basisFun K (Fin n) : Fin n → Fin n → K) := by
      funext j
      rw [Pi.basisFun_apply]
    rw [he, (Pi.basisFun K (Fin n)).span_eq]
    trivial
  constructor
  · intro h
    have hs := (fold_spec (List.ofFn (fun i : Fin m => A i))
      (fun j : Fin n => Pi.single j 1) x).mp h
    apply LinearMap.mem_ker.mpr
    funext i
    simpa [Matrix.mulVec] using hs.2 (A i)
      ((List.mem_ofFn (f := fun j : Fin m => A j)).mpr ⟨i, rfl⟩)
  · intro h
    apply (fold_spec (List.ofFn (fun i : Fin m => A i))
      (fun j : Fin n => Pi.single j 1) x).mpr
    refine ⟨hinit, ?_⟩
    intro a ha
    obtain ⟨i, rfl⟩ := (List.mem_ofFn (f := fun j : Fin m => A j)).mp ha
    have hk : A.mulVec x = 0 := LinearMap.mem_ker.mp h
    simpa [Matrix.mulVec] using congrFun hk i
