import OMAStatements.S_mo_201487
import Mathlib
open OMA.S_mo_201487
open scoped BigOperators
private theorem reflD (i j : H) : A (true,i) (true,j) = D i j := by
  unfold D A band
  have h : Nat.dist (idx (true,i)) (idx (true,j)) = Nat.dist (idx (false,i)) (idx (false,j)) := by
    simp only [idx, Nat.dist]; have := i.isLt; have := j.isLt; omega
  rw [h]
private theorem reflB (i j : H) : A (true,i) (false,j) = B i j := by
  unfold B A band
  have h : Nat.dist (idx (true,i)) (idx (false,j)) = Nat.dist (idx (false,i)) (idx (true,j)) := by
    simp only [idx, Nat.dist]; have := i.isLt; have := j.isLt; omega
  rw [h]
private theorem row (b : Bool) (i : H) (x : I → ℝ) : A.mulVec x (b,i) = ∑ j : H, (A (b,i) (false,j)*x (false,j) + A (b,i) (true,j)*x (true,j)) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_add_distrib, add_comm]
theorem OMA.solution : type_of% @OMA.S_mo_201487.main := by
  constructor
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · funext i
      simp only [plus]
      rw [row false i x, row true i x]
      simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, reflD, reflB]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [D, B, plus]
      ring
    · funext i
      simp only [minus]
      rw [row false i x, row true i x]
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, reflD, reflB]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [D, B, minus]
      ring
    · funext ⟨b,i⟩; cases b <;> simp [join, plus, minus] <;> ring
  · intro u v; constructor <;> funext i <;> simp [join, plus, minus] <;> ring
