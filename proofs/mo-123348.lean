import OMAStatements.S_mo_123348
import Mathlib

open Polynomial TensorProduct
open scoped TensorProduct

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123348.main) := by
  intro h
  let R := Polynomial ℂ
  let e : R →+* ℂ := Polynomial.constantCoeff
  letI : Algebra R ℂ := e.toAlgebra
  have es : Function.Surjective (algebraMap R ℂ) := fun z => ⟨C z, by change (C z).coeff 0 = z; simp⟩
  let f : R →ₗ[R] R := LinearMap.mul R R X
  let g : R →ₗ[R] ℂ := Algebra.linearMap R ℂ
  have inj : Function.Injective f := fun a b hab => mul_left_cancel₀ X_ne_zero hab
  have ex : Function.Exact f g := by
    intro p
    change p.coeff 0 = 0 ↔ ∃ q, X * q = p
    rw [← X_dvd_iff]
    exact exists_congr fun q => eq_comm
  have hi := h ℂ R ℂ es R R ℂ f g inj ex es
  have hx : (algebraMap R ℂ) X = 0 := by change (X : R).coeff 0 = 0; simp
  have hz : (f.lTensor ℂ) ((1 : ℂ) ⊗ₜ[R] (1 : R)) = 0 := by
    change (1 : ℂ) ⊗ₜ[R] ((X : R) * 1) = 0
    apply (TensorProduct.rid R ℂ).injective
    simp [Algebra.smul_def, hx]
  have heq := hi (hz.trans (map_zero _).symm)
  have he := congrArg (TensorProduct.rid R ℂ) heq
  simpa using he
