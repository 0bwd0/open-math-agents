import OMAStatements.S_mo_184768
import Mathlib
open OMA.S_mo_184768

theorem OMA.solution : type_of% @OMA.S_mo_184768.main := by
  intro a
  refine ⟨Quotient.lift (fun f : C(ℝ, ℝ) => deriv (f : ℝ → ℝ) a) (fun f g h => Filter.EventuallyEq.deriv_eq h), fun _ => rfl, ?_⟩
  rintro ⟨E, h⟩
  have h₁ := h (ContinuousMap.id ℝ)
  have h₀ := h (ContinuousMap.const ℝ a)
  change deriv (fun x : ℝ => x) a = E a at h₁
  change deriv (fun _ : ℝ => a) a = E a at h₀
  rw [deriv_id''] at h₁
  rw [deriv_const] at h₀
  linarith
