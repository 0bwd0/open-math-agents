import OMAStatements.S_mo_510784
import Mathlib

open Matrix OMA.S_mo_510784

theorem OMA.solution : type_of% @OMA.S_mo_510784.main := by
  constructor
  · intro m n hm hn B d hd P C A hP hC hBC b y x
    have hAy : A *ᵥ y = b := by
      change (B * diagonal d) *ᵥ (diagonal _ *ᵥ (C *ᵥ b)) = b
      rw [mulVec_mulVec,Matrix.mul_assoc,diagonal_mul_diagonal]
      simp only [mul_inv_cancel₀ (hd _).ne', diagonal_one, Matrix.mul_one, mulVec_mulVec,hBC,one_mulVec]
    let Q := P * A
    have hQ : Q.transpose = Q := hP.2.2.2
    have hy : Q *ᵥ y = x := by change (P * A) *ᵥ y = P *ᵥ b; rw [← mulVec_mulVec,hAy]
    have hx : Q *ᵥ x = x := by dsimp [Q,x]; rw [mulVec_mulVec,hP.2.1]
    have hort : x ⬝ᵥ (x-y) = 0 := by
      calc
        _ = (Q *ᵥ x) ⬝ᵥ (x-y) := by rw [hx]
        _ = x ⬝ᵥ (Q *ᵥ (x-y)) := by rw [dotProduct_mulVec, ← mulVec_transpose, hQ]
        _ = 0 := by rw [mulVec_sub,hx,hy,sub_self,dotProduct_zero]
    have hxy : x ⬝ᵥ x = x ⬝ᵥ y := by rw [dotProduct_sub, sub_eq_zero] at hort; exact hort
    have hs (z : Fin n → ℝ) : sqNorm z = z ⬝ᵥ z := by simp [sqNorm,dotProduct,pow_two]
    have he : sqNorm (x-y) = sqNorm y - sqNorm x := by
      rw [hs,hs,hs,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm y x,← hxy]; ring
    refine ⟨he, fun i => ?_⟩
    rw [← he]
    exact Finset.single_le_sum (f := fun j => ((x-y) j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  · intro H
    let B : Matrix (Fin 1) (Fin 2) ℝ := !![2,1]
    let d : Fin 2 → ℝ := ![2,1]
    let C : Matrix (Fin 2) (Fin 1) ℝ := !![2/5;1/5]
    let P : Matrix (Fin 2) (Fin 1) ℝ := !![4/17;1/17]
    have hd : ∀ i, 0 < d i := by intro i; fin_cases i <;> norm_num [d]
    have hl : Lower B 5 := by
      intro x
      simp [B,sqNorm,dotProduct,mulVec,mul_apply,Fin.sum_univ_two,transpose_apply]
      apply le_of_eq; ring
    have hk : ∀ i j, |(d i)⁻¹ * B j i| ≤ 1 := by
      intro i j; fin_cases i <;> fin_cases j <;> norm_num [d,B]
    have hC : Penrose B C := by
      refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [B,C,mul_apply,transpose_apply,Fin.sum_univ_two]
    have hA : B * diagonal d = !![4,1] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [mul_diagonal,B,d]
    have hP : Penrose (B * diagonal d) P := by
      rw [hA]
      refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [P,mul_apply,transpose_apply,Fin.sum_univ_two]
    have h := H 1 2 (by decide) (by decide) B d hd 5 1 (by norm_num) hl (by norm_num) hk P C hC hP ![1]
    dsimp only at h
    have hh := h (by intro i; fin_cases i <;> norm_num [C,d,mulVec,dotProduct,sqNorm]) 0
    norm_num [P,mulVec,dotProduct,sqNorm] at hh
