import OMAStatements.S_mo_75127
import Mathlib

open OMA.S_mo_75127
open scoped Matrix

namespace Counter75127
private def d : Fin 4 → ℤ := ![1,5,25,125]
private def P : Mat 4 := !![2,1,0,0;5,3,0,0;0,0,1,0;0,0,0,1]
private def Q : Mat 4 := !![3,-5,0,0;-1,2,0,0;0,0,1,0;0,0,0,1]
private abbrev good (A : Mat 4) : Prop :=
  ((A 0 0 : ZMod 5) = 1 ∨ (A 0 0 : ZMod 5) = -1) ∧
  (A 1 0 : ZMod 5) = 0 ∧ (A 2 0 : ZMod 5) = 0 ∧ (A 3 0 : ZMod 5) = 0
private lemma letter_good {A} (h : Letter d A) : good A := by
  rcases h with ⟨i,j,hij,he,rfl⟩ | ⟨i,rfl⟩ | ⟨i,j,s,hs,hij,rfl⟩
  · revert i j; decide
  · revert i; decide
  · rcases hs with rfl | rfl <;> revert i j <;> decide
private lemma mul_good {A B : Mat 4} (ha : good A) (hb : good B) : good (A * B) := by
  rcases ha with ⟨a,h1,h2,h3⟩
  rcases hb with ⟨b,g1,g2,g3⟩
  unfold good
  rcases a with a | a <;> rcases b with b | b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, a,b,h1,h2,h3,g1,g2,g3]
private lemma prod_good (w : List (Mat 4)) (h : ∀ A ∈ w, Letter d A) : good w.prod := by
  induction w with
  | nil => decide
  | cons A w ih => exact mul_good (letter_good (h A (by simp))) (ih (fun B hb => h B (by simp [hb])))
end Counter75127

open Counter75127 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75127.main) := by
  intro h
  have hp : P.det = 1 := by simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]
  have hq : Q.det = 1 := by simp [Q, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]
  obtain ⟨w,hw,he⟩ := h 4 (by decide) d (by decide) (by decide) P Q (hp ▸ isUnit_one) (hq ▸ isUnit_one) (by ext i j; fin_cases i <;> fin_cases j <;> decide)
  have hg := prod_good w hw
  rw [he] at hg
  exact (by decide : ¬good P) hg
