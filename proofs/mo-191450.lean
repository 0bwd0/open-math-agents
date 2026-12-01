import OMAStatements.S_mo_191450
import Mathlib
open Polynomial OMA.S_mo_191450

theorem OMA.solution : type_of% @OMA.S_mo_191450.main := by
  classical
  intro n d η ω _
  let e := degreeLTEquiv ℂ (d+1)
  let f := (A d η ω).mulVecLin
  have h : ∀ x, e.symm x ∈ Z d η ω ↔ x ∈ f.ker := by
    intro x
    change (∀ i, eval (ω i) (derivative (∑ j : Fin (d+1), monomial j.val (x j))) = η i * eval (ω i) (∑ j : Fin (d+1), monomial j.val (x j))) ↔ (A d η ω).mulVec x = 0
    simp only [funext_iff, Matrix.mulVec, dotProduct, Pi.zero_apply, A, derivative_sum, eval_finset_sum, derivative_monomial, eval_monomial, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    congr! 2 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  have he : (Z d η ω).map e.toLinearMap = f.ker := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩; exact (h _).mp (by simpa using hy)
    · intro hx; exact ⟨_, (h x).mpr hx, e.apply_symm_apply x⟩
  have hd := (e.submoduleMap (Z d η ω)).finrank_eq
  rw [he] at hd
  have hr := f.finrank_range_add_finrank_ker
  change Module.finrank ℂ f.range + _ = _ at hr
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
  change Module.finrank ℂ (Z d η ω) = d+1 - Module.finrank ℂ f.range
  omega
