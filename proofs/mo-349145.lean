import OMAStatements.S_mo_349145
import Mathlib
open OMA.S_mo_349145 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_349145.main := by
  constructor
  · intro n A hn hsym hnon hd
    have hs (i : Fin n) := Real.sqrt_pos.2 (hd i)
    have hs2 (i : Fin n) := Real.sq_sqrt (hd i).le
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      simp only [W, ← Finset.sum_div]
      exact div_self (hd i).ne'
    · intro i j
      simp only [S, hsym i j, mul_comm (Real.sqrt (deg A i)) (Real.sqrt (deg A j))]
    · ext i j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, W, S]
      field_simp [(hs i).ne', (hs j).ne', (hd i).ne']
      linear_combination -A i j * hs2 i
    · intro i
      calc
        _ = ∑ j, A i j / Real.sqrt (deg A i) := by
          apply Finset.sum_congr rfl
          intro j _
          dsimp [S]
          field_simp [(hs i).ne', (hs j).ne']
        _ = deg A i / Real.sqrt (deg A i) := by rw [← Finset.sum_div]; rfl
        _ = _ := by apply (div_eq_iff (hs i).ne').2; nlinarith [hs2 i]
  · simp only [Fin.sum_univ_three, S, deg]
    change (0:ℝ) / (Real.sqrt (0+1+0) * Real.sqrt (0+1+0)) + 1 / (Real.sqrt (0+1+0) * Real.sqrt (1+0+1)) + 0 / (Real.sqrt (0+1+0) * Real.sqrt (0+1+0)) ≠ 1
    norm_num
