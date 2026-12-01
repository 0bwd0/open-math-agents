import OMAStatements.S_mo_107992
import Mathlib

open scoped NNReal
open OMA.S_mo_107992

theorem OMA.solution : type_of% @OMA.S_mo_107992.main := by
  classical
  intro n m hn hm x y c d i k δ ε hv hc hd hδ hε
  have he : 0 ≤ ε := (norm_nonneg _).trans (hε i).le
  have hdn : ‖d‖ ≤ ‖c‖ + δ := calc
    ‖d‖ = ‖c - (c - d)‖ := by simp
    _ ≤ ‖c‖ + ‖c - d‖ := norm_sub_le _ _
    _ ≤ _ := by linarith
  have h₁ := real_inner_le_norm (c - d) (x i - x k)
  rw [inner_sub_left] at h₁
  have h₂ := real_inner_le_norm d (x i - y i)
  have h₃ := real_inner_le_norm d (y k - x k)
  rw [inner_sub_right] at h₂
  rw [inner_sub_right, norm_sub_rev (y k)] at h₃
  have ha := mul_le_mul_of_nonneg_right hδ.le (norm_nonneg (x i - x k))
  have hb := mul_le_mul_of_nonneg_left (hε i).le (norm_nonneg d)
  have hf := mul_le_mul_of_nonneg_left (hε k).le (norm_nonneg d)
  have hg := mul_le_mul_of_nonneg_right hdn he
  have hmem : inner ℝ c (x i - x k) ≤ δ * ‖x i - x k‖ + 2 * (‖c‖ + δ) * ε := by
    rw [inner_sub_right d] at h₁
    linarith [hd i]
  have hr : ‖x i - x k‖₊ ≤ radius x c i δ ε := by
    unfold radius
    apply le_trans _ (Finset.le_sup (Finset.mem_univ k))
    simp [hmem]
  have hrr : ‖x i - x k‖ ≤ (radius x c i δ ε : ℝ) := hr
  calc
    ‖x i - y k‖ ≤ ‖x i - x k‖ + ‖x k - y k‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < _ := add_lt_add_of_le_of_lt hrr (hε k)
