import Mathlib
/-! # Negligibility of the boundary implies Jordan measurability
Source: https://mathoverflow.net/questions/491277
-/
namespace OMA.S_mo_491277
open Set MeasureTheory BoxIntegral
/-- The indicator of a bounded set with negligible frontier is Riemann integrable on every enclosing closed rectangle. -/
theorem main : ∀ (n : ℕ) (_ : 0 < n) (A : Set (Fin n → ℝ)), Bornology.IsBounded A → volume (frontier A) = 0 → ∀ B : Box (Fin n), A ⊆ B.Icc → BoxIntegral.Integrable B IntegrationParams.Riemann (A.indicator (fun _ => (1 : ℝ))) volume.toBoxAdditive.toSMul := by sorry
end OMA.S_mo_491277
