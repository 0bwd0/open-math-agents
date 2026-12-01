import OMAStatements.S_mo_322375
import Mathlib

open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_322375.main := by
  intro X K hK
  dsimp only
  let H := RKHS.OfKernel K
  have h : RKHS.kernel H = K := RKHS.OfKernel.kernel_ofKernel
  refine ⟨h, ?_, ?_, ?_⟩
  · apply top_unique
    rw [← RKHS.kerFun_dense H]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨x, v, rfl⟩
    have he : RKHS.kerFun H x v = v • RKHS.kerFun H x (1 : ℝ) := by
      rw [← map_smul]; simp
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  · intro x f
    simp [RKHS.kerFun_inner]
  · intro m n a b x y
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      RKHS.kerFun_inner, RKHS.kerFun_apply, mul_assoc]
    simp
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
