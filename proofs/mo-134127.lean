import OMAStatements.S_mo_134127
import Mathlib

open OMA.S_mo_134127 in
theorem OMA.solution : type_of% @OMA.S_mo_134127.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have e0 : J.mulVec x 0 = x 1 := by
      simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have e1 : J.mulVec x 1 = x 2 := by
      simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have e2 : J.mulVec x 2 = 0 := by
      simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    constructor
    · rintro ⟨c, hc⟩
      have h0 := congrFun hc 0
      have h1 := congrFun hc 1
      have h2 := congrFun hc 2
      simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2
      rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
      by_cases hc0 : c = 0
      · subst hc0; simp at h0 h1; exact ⟨h0, h1⟩
      · have hx2 : x 2 = 0 := by
          rcases mul_eq_zero.mp h2.symm with h | h
          · exact absurd h hc0
          · exact h
        have hx1 : x 1 = 0 := by
          rw [hx2] at h1
          rcases mul_eq_zero.mp h1.symm with h | h
          · exact absurd h hc0
          · exact h
        exact ⟨hx1, hx2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨0, ?_⟩
      funext i
      fin_cases i
      · simp [e0, h1]
      · simp [e1, h2]
      · simp [e2]
  · intro T h1 h2
    refine ⟨T 0 0, ?_⟩
    have a : ∀ i j, (T * J) i j = (J * T) i j := fun i j => by rw [h1]
    have b : ∀ i j, (T * J.conjTranspose) i j = (J.conjTranspose * T) i j :=
      fun i j => by rw [h2]
    simp [J, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply] at a b
    have a00 := a 0 0
    have a01 := a 0 1
    have a02 := a 0 2
    have a10 := a 1 0
    have a11 := a 1 1
    have a12 := a 1 2
    have a20 := a 2 0
    have a21 := a 2 1
    have a22 := a 2 2
    have b00 := b 0 0
    have b01 := b 0 1
    have b02 := b 0 2
    have b10 := b 1 0
    have b11 := b 1 1
    have b12 := b 1 2
    have b20 := b 2 0
    have b21 := b 2 1
    have b22 := b 2 2
    simp at a00 a01 a02 a10 a11 a12 a20 a21 a22 b00 b01 b02 b10 b11 b12 b20 b21 b22
    clear a b h1 h2
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> grind
  · refine ⟨{ carrier := {x | x 2 = 0}, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }, ?_, ?_, ?_⟩
    · intro a b ha hb; simp only [Set.mem_ofPred_eq, Pi.add_apply] at *; rw [ha, hb, add_zero]
    · simp
    · intro c x hx; simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *; rw [hx, mul_zero]
    · rw [Set.ssubset_iff_of_subset]
      · refine ⟨![0, 1, 0], by simp, ?_⟩
        simp [axis]
      · intro x hx; exact hx.2
    · rw [Set.ssubset_iff_of_subset (Set.subset_univ _)]
      refine ⟨![0, 0, 1], trivial, ?_⟩
      simp
    · intro x hx
      show J.mulVec x 2 = 0
      simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

