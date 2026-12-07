import OMAStatements.S_mo_385948
import Mathlib

theorem key385948 {n : ℕ} {R : Type} [CommRing R] (A B : Matrix (Fin n) (Fin n) R)
    (l m : Fin n → R) :
    (A * Matrix.diagonal l + B * Matrix.diagonal m).permanent =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset,
        ((∏ i ∈ t, l i) * ∏ i ∈ Finset.univ \ t, m i) *
          (OMA.S_mo_385948.mixedColumns A B t).permanent := by
  simp only [Matrix.permanent, Matrix.add_apply, Matrix.mul_diagonal, Finset.prod_add,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun σ _ => ?_))
  have h1 : ∏ i, OMA.S_mo_385948.mixedColumns A B t (σ i) i =
      (∏ i ∈ t, A (σ i) i) * ∏ i ∈ Finset.univ \ t, B (σ i) i := by
    rw [← Finset.prod_mul_prod_compl t, Finset.compl_eq_univ_sdiff]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      simp [OMA.S_mo_385948.mixedColumns, hi]
    · apply Finset.prod_congr rfl
      intro i hi
      have : i ∉ t := (Finset.mem_sdiff.mp hi).2
      simp [OMA.S_mo_385948.mixedColumns, this]
  rw [h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_385948.main := by
  intro p n _ hp A B _ _
  constructor
  · intro H s
    have h := H (fun j => if j ∈ s then 1 else 0) (fun j => if j ∈ s then 0 else 1)
    convert h using 2
    ext i j
    by_cases hj : j ∈ s <;> simp [OMA.S_mo_385948.mixedColumns, Matrix.mul_diagonal, hj]
  · intro H l m
    rw [key385948]
    apply Finset.sum_eq_zero
    intro t _
    rw [H t, mul_zero]
