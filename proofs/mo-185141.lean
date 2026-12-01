import OMAStatements.S_mo_185141
import Mathlib
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_185141.main := by
  refine ⟨(C 2 * X - 1) * (C 3 * X - 1), ?_, ?_⟩
  · intro p hp φ
    have h : IsUnit (3 : ℤ_[p]) ∨ IsUnit (-2 : ℤ_[p]) := IsLocalRing.isUnit_or_isUnit_of_add_one (by norm_num)
    rcases h with h | h
    · refine ⟨↑h.unit⁻¹, ?_⟩
      simp [map_ofNat, h.mul_val_inv]
    · have h' : IsUnit (2 : ℤ_[p]) := by simpa using h.neg
      refine ⟨↑h'.unit⁻¹, ?_⟩
      simp [map_ofNat, h'.mul_val_inv]
  · rintro ⟨x, hx⟩
    simp only [eval_mul, eval_sub, eval_C, eval_X, eval_one] at hx
    have h := congrArg (PowerSeries.constantCoeff (R := ℤ)) hx
    simp only [map_mul, map_sub, map_one, map_ofNat, map_zero, mul_eq_zero] at h
    omega
