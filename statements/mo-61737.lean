import Mathlib

/-! # Boundary defining functions for hyperbolic surfaces
https://mathoverflow.net/questions/61737

Work in the standard horocyclic cusp chart, lifted in the periodic horizontal
coordinate. The core is entered at height `b`. Thus the distance to the core
is the infimum of the upper-half-plane distances to the horocycle at `b`
(every path to the core meets it). We use the hyperbolic law of cosines
`cosh d = 1 + |z-w|²/(2 Im z Im w)`. The smooth compactification chart has
coordinates `(t,x)` with `t=1/y`; `x` is a local lift from the cusp circle.
-/
namespace OMA.S_mo_61737
open scoped ContDiff
noncomputable def coreDist (b x y : ℝ) : ℝ :=
  ⨅ u : ℝ, Real.arcosh (1 + ((x-u)^2 + (y-b)^2)/(2*y*b))

theorem main : ∀ b : ℝ, 0 < b → ∃ ρ : ℝ × ℝ → ℝ,
    ContDiff ℝ ∞ ρ ∧
    (∀ x y : ℝ, b ≤ y → ρ (y⁻¹,x) = Real.exp (-coreDist b x y)) ∧
    (∀ x : ℝ, ρ (0,x) = 0 ∧ fderiv ℝ ρ (0,x) (1,0) = b ∧ fderiv ℝ ρ (0,x) ≠ 0) := by sorry
end OMA.S_mo_61737
