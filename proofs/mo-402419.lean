import OMAStatements.S_mo_402419
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402419.main := by
  intro A _ φ hφ
  constructor
  · intro h a
    have e := h (SemidirectProduct.inl a) (SemidirectProduct.inr (Multiplicative.ofAdd 1))
    have e2 := congrArg SemidirectProduct.left e
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.left_inr,
      SemidirectProduct.right_inl, SemidirectProduct.right_inr, map_one, hφ] at e2
    simp only [MulAut.one_apply, mul_one, MulEquiv.inv_apply, one_mul] at e2
    calc a * a = a * a⁻¹ := by rw [← e2]
      _ = 1 := mul_inv_cancel a
  · intro h x y
    have hinv : ∀ a : A, a⁻¹ = a := fun a => by
      rw [inv_eq_iff_mul_eq_one]; exact h a
    have hall : ∀ (g : Multiplicative (ZMod 2)) (a : A), φ g a = a := by
      intro g a
      rcases (show ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1 by decide) g
        with rfl | rfl
      · rw [map_one]; rfl
      · rw [hφ, MulEquiv.inv_apply, hinv]
    ext
    · simp only [SemidirectProduct.mul_left, hall]
      exact mul_comm _ _
    · simp only [SemidirectProduct.mul_right]
      rw [mul_comm]
