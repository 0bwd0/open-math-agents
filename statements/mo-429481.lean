import Mathlib
/-! # Sections of the sum of two copies of the tangent bundle of the 2-sphere
https://mathoverflow.net/questions/429481

Use the embedded sphere model: each triple of a six-vector must be perpendicular to the radius. -/
namespace OMA.S_mo_429481
abbrev V := Fin 3 → ℝ
abbrev W := Fin 6 → ℝ
def sphere (p : V) : Prop := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1
def tangent (p : V) (v : W) : Prop :=
  p 0*v 0 + p 1*v 1 + p 2*v 2 = 0 ∧ p 0*v 3 + p 1*v 4 + p 2*v 5 = 0
theorem main : ∃ F : Fin 4 → V → W, (∀ i, ContDiff ℝ ⊤ (F i)) ∧
  ∀ p, sphere p → (∀ i, tangent p (F i p)) ∧ LinearIndependent ℝ (fun i => F i p) := by sorry
end OMA.S_mo_429481
