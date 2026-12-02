import OMAStatements.S_mo_503731
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_503731.main := by
  intro ι _ _ M N _ _ _ _ P _ _ b B C d W wdeg L
  refine ⟨Matrix.ext fun i j => ?_, ?_⟩
  · have h1 : ((b.cartanMatrix i j : ℤ) : ℝ) = P.pairing i j := by
      simpa using b.algebraMap_cartanMatrixIn_apply ℤ i j
    have h2 := B.two_mul_apply_root_root (i : ι) (j : ι)
    have e1 : (C * diagonal d) i j = 2 * B.form (P.root i) (P.root j) := by
      rw [Matrix.mul_diagonal]
      simp only [C, d, Matrix.map_apply]
      rw [h2]; simp [h1]
    rw [e1, Matrix.add_apply]
    simp only [L, Matrix.sub_apply]
    by_cases hij : i = j
    · subst hij
      simp [W, d]
    · simp [hij, W]
  · intro G _ hG
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, C]
    · rw [hG i j hij]
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hij, SimpleGraph.adjMatrix_apply]
      split_ifs <;> simp
