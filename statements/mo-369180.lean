import Mathlib

/-! # Frêchet differentiability of self-composition on a Banach space
Source: https://mathoverflow.net/questions/369180
-/
namespace OMA.S_mo_369180

theorem main : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E) (ι : E →ₗ[ℝ] (ℝ → ℝ)) (T : E → E), Function.Injective ι ∧ (∀ f, ContDiff ℝ 1 (ι f)) ∧ (∃ f : E, ∃ x y : ℝ, ι f x ≠ ι f y) ∧ (∀ f x, ι (T f) x = ι f (ι f x)) ∧ Differentiable ℝ T := by sorry

end OMA.S_mo_369180
