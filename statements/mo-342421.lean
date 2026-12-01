import Mathlib
/-! # Riemann mapping theorem, boundary
https://mathoverflow.net/questions/342421

The plane formulation and the exterior-domain formulation (infinity adjoined).
In the latter even a continuous disc-valued map satisfies the estimate. -/
namespace OMA.S_mo_342421
open Set Metric

def PlaneClaim : Prop := ∀ (Ω : Set ℂ), Ω.Nonempty → IsOpen Ω → SimplyConnectedSpace Ω → Ω ≠ univ → IsCompact Ωᶜ →
  ∀ (f g : ℂ → ℂ), MapsTo f Ω (ball 0 1) → MapsTo g (ball 0 1) Ω → LeftInvOn g f Ω → RightInvOn g f (ball 0 1) → DifferentiableOn ℂ f Ω → DifferentiableOn ℂ g (ball 0 1) →
  ∀ A : Set ℂ, IsOpen A → frontier Ω ⊆ A → ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ z ∈ Ω, ‖f z‖ = 1 - ε → z ∈ A

theorem main : PlaneClaim ∧ (∀ (U : Set (OnePoint ℂ)), IsOpen U → OnePoint.infty ∈ U → U ≠ univ → SimplyConnectedSpace U →
  ∀ (f : OnePoint ℂ → ℂ), ContinuousOn f U → MapsTo f U (ball 0 1) →
  ∀ A : Set ℂ, IsOpen A → frontier (OnePoint.some ⁻¹' U) ⊆ A → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ z ∈ U, ‖f z‖ = 1 - ε → z ∈ OnePoint.some '' A) := by sorry
end OMA.S_mo_342421
