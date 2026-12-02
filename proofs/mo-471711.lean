import OMAStatements.S_mo_471711
import Mathlib

-- Proof against a statement another account has sent (pull request 135918); not merged yet.

theorem OMA.solution : type_of% @OMA.S_mo_471711.main := by
  intro K _ x₁ y₁ z₁ x₂ y₂ z₂ hx1 hy1 hx2 hy2 hA hC
  intro u v w
  set a₁ := y₁⁻¹ * x₁ with ha1
  set a₂ := y₂⁻¹ * x₂ with ha2
  set b₁ := y₁⁻¹ * z₁ with hb1
  set b₂ := y₂⁻¹ * z₂ with hb2
  have ex1 : x₁ = y₁ * a₁ := by rw [ha1, mul_inv_cancel_left₀ hy1]
  have ex2 : x₂ = y₂ * a₂ := by rw [ha2, mul_inv_cancel_left₀ hy2]
  have ez1 : z₁ = y₁ * b₁ := by rw [hb1, mul_inv_cancel_left₀ hy1]
  have ez2 : z₂ = y₂ * b₂ := by rw [hb2, mul_inv_cancel_left₀ hy2]
  have hc1 : x₁⁻¹ * y₁ = a₁⁻¹ := by rw [ha1, mul_inv_rev, inv_inv]
  have hc2 : x₂⁻¹ * y₂ = a₂⁻¹ := by rw [ha2, mul_inv_rev, inv_inv]
  have hd1 : x₁⁻¹ * z₁ = a₁⁻¹ * b₁ := by
    rw [← hc1, hb1, mul_assoc, mul_inv_cancel_left₀ hy1]
  have hd2 : x₂⁻¹ * z₂ = a₂⁻¹ * b₂ := by
    rw [← hc2, hb2, mul_assoc, mul_inv_cancel_left₀ hy2]
  have hna1 : a₁ ≠ 0 := mul_ne_zero (inv_ne_zero hy1) hx1
  have hna2 : a₂ ≠ 0 := mul_ne_zero (inv_ne_zero hy2) hx2
  set A := a₂ - a₁ with hAdef
  set B := b₂ - b₁ with hBdef
  have hu : u = -(A⁻¹ * B) := rfl
  have hAu : A * u + B = 0 := by
    rw [hu, mul_neg, mul_inv_cancel_left₀ hA]; abel
  set C := a₂⁻¹ - a₁⁻¹ with hCdef
  set D := a₂⁻¹ * b₂ - a₁⁻¹ * b₁ with hDdef
  have hv : v = -(C⁻¹ * D) := by
    show -((x₂⁻¹ * y₂ - x₁⁻¹ * y₁)⁻¹ * (x₂⁻¹ * z₂ - x₁⁻¹ * z₁)) = _
    rw [hc1, hc2, hd1, hd2]
  have hCne : C ≠ 0 := by
    rw [hCdef, ← hc1, ← hc2]; exact hC
  have key : C * (a₁ * u + b₁) = D - a₂⁻¹ * (A * u + B) + (a₂⁻¹ * a₂) * u - (a₁⁻¹ * a₁) * u := by
    rw [hCdef, hDdef, hAdef, hBdef]; noncomm_ring
  rw [hAu, inv_mul_cancel₀ hna2, inv_mul_cancel₀ hna1] at key
  have key' : C * (a₁ * u + b₁) = D := by rw [key]; noncomm_ring
  have hv' : v = -(a₁ * u + b₁) := by
    rw [hv, ← key', ← mul_assoc, inv_mul_cancel₀ hCne, one_mul]
  have hw : w = 1 := rfl
  rw [hw, hv', ex1, ex2, ez1, ez2]
  constructor
  · noncomm_ring
  · have : y₂ * a₂ * u + y₂ * -(a₁ * u + b₁) + y₂ * b₂ * 1 = y₂ * (A * u + B) := by
      rw [hAdef, hBdef]; noncomm_ring
    rw [this, hAu, mul_zero]
