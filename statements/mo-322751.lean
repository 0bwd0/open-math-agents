import Mathlib

/-!
# Uniqueness for a hyperbolic pentagon boundary-value problem

Source: https://mathoverflow.net/questions/322751

The pentagon is described by its counterclockwise vertices in the Klein disk.
The map to the conformal Poincaré disk sends each straight side to a hyperbolic
geodesic segment. Angles are measured between the image tangents in the
conformal disk. The statement formalizes the question of at most one solution.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_322751

/-- The open unit disk used in both disk models of the hyperbolic plane. -/
def disk : Set ℂ := Metric.ball 0 1

/-- Change from Klein coordinates to conformal Poincaré coordinates. -/
noncomputable def toPoincare (z : ℂ) : ℂ :=
  z / (1 + (Real.sqrt (1 - ‖z‖ ^ 2) : ℂ))

/-- The π/3 angle condition in conformal coordinates, with cyclic indexing. -/
def HasPentagonAngles (v : Fin 5 → ℂ) : Prop :=
  ∀ j, let d := fderiv ℝ toPoincare (v j)
    let u := d (v (j - 1) - v j)
    let w := d (v (j + 1) - v j)
    2 * ((star u) * w).re = ‖u‖ * ‖w‖

/-- Each directed Klein side has all nonincident vertices strictly to its left. -/
def IsConvexPentagon (v : Fin 5 → ℂ) : Prop :=
  (∀ j, v j ∈ disk) ∧
    ∀ j k, k ≠ j → k ≠ j + 1 →
      ((star (v (j + 1) - v j)) * (v k - v j)).im > 0

/-- A tuple of holomorphic functions satisfying the five reality conditions on each side. -/
def IsSolution (v : Fin 5 → ℂ) (f : Fin 5 → ℂ → ℂ) : Prop :=
  (∀ j, DifferentiableOn ℂ (f j) disk) ∧
  (∀ z ∈ disk, ∑ j, f j z = 1) ∧
  ∀ (j : Fin 5) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
    let z := toPoincare ((1 - (t : ℂ)) * v j + (t : ℂ) * v (j + 1))
    let τ := Complex.exp ((2 * (Real.pi : ℂ) / 3) * Complex.I)
    (f j z).im = 0 ∧
    (τ * f (j + 1) z).im = 0 ∧
    (star τ * f (j - 1) z).im = 0 ∧
    (f (j + 1) z + f (j - 2) z).im = 0 ∧
    (f (j - 1) z + f (j + 2) z).im = 0

theorem main : ∀ (v : Fin 5 → ℂ), IsConvexPentagon v → HasPentagonAngles v →
    ∀ (f g : Fin 5 → ℂ → ℂ), IsSolution v f → IsSolution v g →
      ∀ j, Set.EqOn (f j) (g j) disk := by
  sorry

end OMA.S_mo_322751
