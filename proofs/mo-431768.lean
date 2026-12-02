import OMAStatements.S_mo_431768

open Finset
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_431768.main := by
  intro E _ _ m n M hM
  refine ⟨?_, ?_, by simp⟩
  · intro x y hx hy
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have hle : inner ℝ (x i) (y j) ≤ 1 := by simpa [hx i, hy j] using real_inner_le_norm (x i) (y j)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hle (hM i j)
  · intro u hu
    simp [real_inner_self_eq_norm_sq, hu]
