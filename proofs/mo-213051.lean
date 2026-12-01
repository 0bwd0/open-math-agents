import OMAStatements.S_mo_213051
import Mathlib

open scoped TensorProduct
open OMA.S_mo_213051

theorem OMA.solution : type_of% @OMA.S_mo_213051.main := by
  intro A _ _ _ _ Δ h
  let P := Submodule.span ℂ {z | ∃ a b : A, z = Δ a * ((1 : A) ⊗ₜ[ℂ] b)}
  change P = ⊤
  apply top_unique
  intro z hz
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => exact P.zero_mem
  | add x y hx hy => exact P.add_mem hx hy
  | tmul a b =>
    have ha : a ∈ Submodule.span ℂ (coefficients Δ) := by rw [h]; trivial
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n,u,hu,_,hd,i,j,rfl⟩ := hx
      have row (l : Fin n) : (∑ k, u l k * star (u j k)) = (1 : Matrix (Fin n) (Fin n) A) l j := by
        simpa [Matrix.mul_apply] using congrArg (fun m : Matrix (Fin n) (Fin n) A => m l j) hu
      have he : (∑ k, Δ (u i k) * ((1 : A) ⊗ₜ[ℂ] (star (u j k) * b))) = u i j ⊗ₜ[ℂ] b := by
        simp only [hd, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [Finset.sum_comm]
        simp only [← TensorProduct.tmul_sum, ← mul_assoc, ← Finset.sum_mul, row]
        classical
        simp [Matrix.one_apply, ite_mul, TensorProduct.tmul_ite]
      rw [← he]
      exact P.sum_mem fun k _ => Submodule.subset_span ⟨_, _, rfl⟩
    | zero => simpa using P.zero_mem
    | add x y _ _ hx hy => simpa [TensorProduct.add_tmul] using P.add_mem hx hy
    | smul r x _ hx => simpa [TensorProduct.smul_tmul'] using P.smul_mem r hx
