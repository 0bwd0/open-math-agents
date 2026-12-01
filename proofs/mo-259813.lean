import OMAStatements.S_mo_259813
import Mathlib

open Matrix
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_259813.main := by
  intro n hn A B C hA _ _ _ hC U η _ hU hB
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have ht : 0 < A.trace := hA.trace_pos
  let D := C * U
  have hdiag (j : Fin n) : (D.transpose * D) j j = ∑ i, (D i j)^2 := by
    simp [Matrix.mul_apply, sq]
  have hcon : U.transpose * A * U = D.transpose * D := by
    rw [hC]; simp [D, Matrix.transpose_mul, Matrix.mul_assoc]
  have htr : (D.transpose * D).trace = A.trace := by
    rw [← hcon, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
  have hnum : (A * B).trace = ((D.transpose * D) * diagonal η).trace := by
    rw [← hcon, hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  dsimp only
  refine ⟨fun j => Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) ht.le), ?_, ?_⟩
  · change (∑ j, ∑ i, (D i j)^2 / A.trace) = 1
    have HH : (∑ j, ∑ i, (D i j)^2) = A.trace := by
      simpa only [Matrix.trace, Matrix.diag, hdiag] using htr
    simp_rw [← Finset.sum_div]
    rw [HH, div_self ht.ne']
  · rw [hnum]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, hdiag, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_div]
    dsimp only [D]
    ring
