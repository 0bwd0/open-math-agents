import OMAStatements.S_mo_433010
import Mathlib

open OMA.S_mo_433010

private theorem binary (t : ZMod 2) : t = 0 ∨ t = 1 := by revert t; decide

theorem OMA.solution : type_of% @OMA.S_mo_433010.main := by
  intro A _ f
  constructor
  · rintro ⟨g, rfl, _⟩
    constructor
    · intro a x hx
      change g x = 0 at hx
      change g (a * x) = 0
      rw [map_mul, hx, mul_zero]
    · intro x
      change g (x * x - x) = 0
      rw [map_sub, map_mul]
      rcases binary (g x) with h | h <;> simp [h]
  · rintro ⟨ideal, square⟩
    have mult (a b : A) : f (a * b) = f a * f b := by
      rcases binary (f b) with hb | hb
      · rw [hb, mul_zero]
        exact ideal a b hb
      rcases binary (f a) with ha | ha
      · rw [ha, zero_mul, mul_comm a b]
        exact ideal b a ha
      have hd : b - a ∈ f.ker := by change f (b - a) = 0; simp [hb, ha]
      have he := ideal a (b - a) hd
      change f (a * (b - a)) = 0 at he
      rw [mul_sub, map_sub, sub_eq_zero] at he
      have hs := square a
      change f (a * a - a) = 0 at hs
      rw [map_sub, sub_eq_zero] at hs
      simp [he, hs, ha, hb]
    let g : A →ₙ+* ZMod 2 := { f with map_mul' := mult }
    refine ⟨g, rfl, ?_⟩
    intro h hh
    ext x
    exact DFunLike.congr_fun hh x
