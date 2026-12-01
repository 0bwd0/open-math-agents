import OMAStatements.S_mo_370969
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370969.main := by
  intro K _ p _ _ n _ A b
  let L := AlgebraicClosure K
  let f := algebraMap K L
  let e (i : Fin n) := iterateFrobeniusEquiv L p i.val
  let M := Matrix.of (fun i j : Fin n => (e i).symm (f (A i j)))
  let c := fun i : Fin n => (e i).symm (f (b i))
  have conv (x : Fin n → L) : (∀ i : Fin n, (∑ j, f (A i j) * x j ^ (p ^ i.val)) = f (b i)) ↔ M.mulVec x = c := by
    have row (i : Fin n) : e i (M.mulVec x i) = ∑ j, f (A i j) * x j ^ (p ^ i.val) := by
      simp [Matrix.mulVec, dotProduct, M, map_sum, map_mul]
      <;> rfl
    constructor
    · intro h
      funext i
      apply (e i).injective
      rw [row, h]
      simp [c]
    · intro h i
      rw [← row, h]
      simp [c]
  change (∃! x : Fin n → L, ∀ i : Fin n, (∑ j, f (A i j) * x j ^ (p ^ i.val)) = f (b i)) ↔ M.det ≠ 0
  simp_rw [conv]
  constructor
  · rintro ⟨x, hx, hu⟩
    have inj : Function.Injective M.mulVec := by
      intro y z hyz
      have he : M.mulVec (x + (y - z)) = c := by rw [Matrix.mulVec_add, Matrix.mulVec_sub, hyz, sub_self, add_zero, hx]
      have h := hu _ he
      have hh : y - z = 0 := by simpa using (add_left_cancel (show x + (y - z) = x + 0 by simpa using h))
      exact sub_eq_zero.mp hh
    exact isUnit_iff_ne_zero.mp ((M.isUnit_iff_isUnit_det).mp (Matrix.mulVec_injective_iff_isUnit.mp inj))
  · intro h
    have inj := Matrix.mulVec_injective_of_det_ne_zero h
    have sur : Function.Surjective M.mulVecLin := LinearMap.injective_iff_surjective.mp inj
    obtain ⟨x, hx⟩ := sur c
    exact ⟨x, hx, fun y hy => inj (hy.trans hx.symm)⟩
