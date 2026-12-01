import OMAStatements.S_mo_292503
import Mathlib
open scoped TensorProduct
open TensorProduct AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_292503.main := by
  intro R S _ _ _ _ h
  obtain ⟨t, ht, h1⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.mp h
  let μ := Algebra.TensorProduct.lmul' (S := S) R
  have he (x : S ⊗[R] S) : x * t = (μ x ⊗ₜ[R] (1:S)) * t := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have hb := sub_eq_zero.mp (by simpa [sub_mul] using ht b)
      simpa [μ, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul] using congrArg (fun z => (a ⊗ₜ[R] (1:S)) * z) hb
    | add x y hx hy => simp [add_mul, map_add, add_tmul, hx, hy]
  letI := μ.toRingHom.toAlgebra
  haveI : IsLocalization.Away t S := IsLocalization.Away.mk t (by change IsUnit (μ t); rw [h1]; exact isUnit_one) (by
    intro s
    refine ⟨0, s ⊗ₜ[R] (1:S), ?_⟩
    change s * μ t ^ 0 = μ _
    simp [μ]) (by
    intro a b hab
    change μ a = μ b at hab
    exact ⟨1, by simpa only [pow_one, mul_comm t] using (he a).trans ((by rw [hab] : (μ a ⊗ₜ[R] (1:S)) * t = (μ b ⊗ₜ[R] 1) * t).trans (he b).symm)⟩)
  exact IsOpenImmersion.of_isLocalization (S := S) t
