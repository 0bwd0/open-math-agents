import OMAStatements.S_mo_352479
import Mathlib

open CategoryTheory OMA.S_mo_352479

theorem OMA.solution : type_of% @OMA.S_mo_352479.main := by
  classical
  intro C _ _ ι _ P s
  let H : Matrix ι s ℝ := fun i A => (Fintype.card (P i ⟶ A.val) : ℝ)
  have gram (A B : s) : (H.conjTranspose * H) A B = ∑ i, H i A * H i B := by
    simp [Matrix.mul_apply]
  have h : (fun A B : s => homKernel P A.val B.val) = (1 : Matrix s s ℝ) + H.conjTranspose * H := by
    funext A B
    simp only [Matrix.add_apply, Matrix.one_apply, gram, homKernel, Subtype.ext_iff]
    rfl
  rw [h]
  exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self H)
