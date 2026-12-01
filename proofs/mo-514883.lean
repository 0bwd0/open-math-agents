import OMAStatements.S_mo_514883
import Mathlib

open OMA.S_mo_514883

theorem OMA.solution : type_of% @OMA.S_mo_514883.main := by
  intro n N hf _ φ
  constructor
  · intro z ⟨a, ⟨x,hx⟩,ha⟩
    refine ⟨a.comp N.subtype, ⟨⟨x ^ N.index,N.pow_index_mem x⟩, ?_⟩, fun y => ha y⟩
    change (a (x ^ N.index)).toAdd ≠ 0
    rw [map_pow, toAdd_pow, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hf.index_ne_zero) hx
  · intro k _ ⟨c,hc⟩ x
    have hi (j : ℕ) (y : N) : (((res N φ)^[j] y : N) : FreeGroup (Fin (n+1))) = φ^[j] y := by
      induction j generalizing y with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl
    have hp (d : ℕ) (y : FreeGroup (Fin (n+1))) : φ^[k*d] y = c^d * y * (c^d)⁻¹ := by
      induction d generalizing y with
      | zero => simp
      | succ d ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply, hc, ih, pow_succ]
        group
    let b : N := ⟨c ^ N.index,N.pow_index_mem c⟩
    have he : (res N φ)^[k*N.index] x = b*x*b⁻¹ := Subtype.ext ((hi _ _).trans (hp _ _))
    rw [he, map_mul, map_mul, map_inv]
    simp [mul_comm]
