import Mathlib
/-! # Semiclassical expansions of eigenvalues of Schrödinger operators
https://mathoverflow.net/questions/84465

Test the proposed universal expansion on the line, for smooth confining real
potentials (so the self-adjoint Schrödinger operator has discrete spectrum).
The Laplacian convention is the positive Laplacian. A real-axis eigenfunction
is a nonzero square-integrable classical solution. The branch is continued
holomorphically to an open region reaching the origin.
-/
namespace OMA.S_mo_84465
open Set Filter MeasureTheory Topology
open scoped ContDiff

def Eigen (V : ℝ → ℝ) (h : ℝ) (e : ℂ) : Prop :=
  ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ MemLp u 2 volume ∧ (∃ x, u x ≠ 0) ∧
    ∀ x, ((-h * deriv (deriv u) x + V x * u x : ℝ) : ℂ) = e * u x

theorem main : ∀ (V : ℝ → ℝ), ContDiff ℝ ∞ V →
    Tendsto V (cocompact ℝ) atTop → ∀ (U : Set ℂ), IsOpen U → IsPreconnected U →
    (∀ h : ℝ, 0 < h → (h : ℂ) ∈ U) → (0 : ℂ) ∈ frontier U →
    ∀ E : ℂ → ℂ, DifferentiableOn ℂ E U → (∀ h : ℝ, 0 < h → Eigen V h (E h)) →
    ∃ a : ℕ → ℂ, ∀ n : ℕ, ∃ C δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      ‖E h - ∑ k ∈ Finset.range (n+1), a k * (h : ℂ)^k‖ ≤ C * h^(n+1) := by sorry
end OMA.S_mo_84465
