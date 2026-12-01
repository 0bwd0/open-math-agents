import OMAStatements.S_mo_83880
import Mathlib

open OMA.S_mo_83880

theorem OMA.solution : type_of% @OMA.S_mo_83880.main := by
  intro w hw a A b B c C hd
  have coord (x y : ℤ) : (entry w a A * x + entry w b B * y = entry w c C) ↔
      a*x+b*y=c ∧ A*x+B*y=C := by
    have form : entry w a A * x + entry w b B * y = entry w (a*x+b*y) (A*x+B*y) := by
      simp only [entry, Int.cast_add, Int.cast_mul]; ring
    rw [form]
    constructor
    · intro h
      have hi := congrArg Complex.im h
      simp [entry, Complex.mul_im] at hi
      have hz : ((A*x+B*y : ℤ) : ℝ) = C := by
        apply mul_right_cancel₀ hw
        simpa using hi
      have hC : A*x+B*y=C := by exact_mod_cast hz
      rw [hC] at h
      unfold entry at h
      have hr := add_right_cancel h
      exact ⟨by exact_mod_cast hr, hC⟩
    · rintro ⟨h,k⟩; rw [h,k]
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨hx,hy⟩ := (coord x y).mp h
    subst c; subst C
    exact ⟨⟨x, by ring⟩, ⟨y, by ring⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    refine ⟨x,y,(coord x y).mpr ⟨?_, ?_⟩⟩
    · apply mul_left_cancel₀ hd
      linear_combination -a * hx - b * hy
    · apply mul_left_cancel₀ hd
      linear_combination -A * hx - B * hy
