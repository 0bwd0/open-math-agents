import Mathlib

/-!
# MathOverflow 491098: Flat distance and curve shortening flow

Source: https://mathoverflow.net/questions/491098

At each fixed positive time before extinction, does curve shortening flow take
flat-norm closeness of smooth embedded closed planar curves to smooth closeness?
The curves are oriented counterclockwise. Smooth closeness is measured up to a
smooth orientation-preserving reparametrization, with finitely many derivatives
in each neighborhood of the smooth topology.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_491098

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A smooth, positively oriented parametrization of an embedded closed curve. -/
def IsCurve (γ : ℝ → Plane) : Prop :=
  ContDiff ℝ ∞ γ ∧ Function.Periodic γ 1 ∧ InjOn γ (Ico 0 1) ∧
    (∀ s, deriv γ s ≠ 0) ∧
    0 < ∫ s in (0 : ℝ)..1, γ s 0 * deriv γ s 1

/-- Pair the current of `γ` with the one-form having coefficient vector `form`. -/
noncomputable def pairing (γ : ℝ → Plane) (form : Plane → Plane) : ℝ :=
  ∫ s in (0 : ℝ)..1, ⟪form (γ s), deriv γ s⟫_ℝ

/-- The dual flat norm uses compactly supported forms with both comass bounds at most one. -/
noncomputable def flatDistance (γ σ : ℝ → Plane) : ℝ :=
  sSup {a : ℝ | ∃ form : Plane → Plane,
    ContDiff ℝ ∞ form ∧ HasCompactSupport form ∧
    (∀ x, ‖form x‖ ≤ 1) ∧
    (∀ x, |(fderiv ℝ form x (PiLp.single 2 0 1)) 1 -
      (fderiv ℝ form x (PiLp.single 2 1 1)) 0| ≤ 1) ∧
    a = |pairing γ form - pairing σ form|}

/-- Orthogonal projection to the line normal to the tangent `v`. -/
noncomputable def normalPart (v z : Plane) : Plane :=
  z - (⟪v, z⟫_ℝ / ‖v‖ ^ 2) • v

/-- A smoothly evolving embedded closed curve through its extinction time `T`. -/
def IsFlowUntil (γ : ℝ → ℝ → Plane) (T : ℝ) : Prop :=
  0 < T ∧ ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => γ p.1 p.2) (Ico 0 T ×ˢ univ) ∧
    (∀ t ∈ Ico 0 T, IsCurve (γ t)) ∧
    (∀ t ∈ Ioo 0 T, ∀ s,
      normalPart (deriv (γ t) s) (deriv (fun u => γ u s) t) =
        (‖deriv (γ t) s‖ ^ 2)⁻¹ • normalPart (deriv (γ t) s) (iteratedDeriv 2 (γ t) s)) ∧
    (∃ x : Plane, ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝[<] T, ∀ s, ‖γ t s - x‖ < ε)

/-- Closeness through derivative order `k`, after changing the circle parameter. -/
def CurvesClose (γ σ : ℝ → Plane) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ s, φ (s + 1) = φ s + 1) ∧ (∀ s, 0 < deriv φ s) ∧
    ∀ j ≤ k, ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv j (σ ∘ φ) s - iteratedDeriv j γ s‖ < ε

theorem main : ∀ (γ : ℝ → ℝ → Plane) (Tγ t : ℝ),
    IsFlowUntil γ Tγ → 0 < t → t < Tγ →
    ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ δ > 0,
      ∀ (σ : ℝ → ℝ → Plane) (Tσ : ℝ), IsFlowUntil σ Tσ → flatDistance (γ 0) (σ 0) < δ →
        t < Tσ ∧ CurvesClose (γ t) (σ t) k ε := by
  sorry

end OMA.S_mo_491098
