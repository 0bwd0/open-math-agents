import Mathlib
/-! # Problem of moments. Some generalisation.
Source: https://mathoverflow.net/questions/86970

Uniqueness from all moment orders and all positive entrywise dilations.
We use ambient representatives of functions and measures on the positive orthant.
-/
namespace OMA.S_mo_86970
open MeasureTheory
abbrev E (d : ℕ) := Fin d → ℝ
def orth (d : ℕ) : Set (E d) := {x | ∀ i, 0 < x i}
noncomputable def moment {d : ℕ} (g : E d → ℝ) (μ : Measure (E d)) (k : ℕ) (p : E d) : ℝ :=
  ∫ x, (g (x * p))^k * Real.exp (-g (x * p)) ∂μ

theorem main : ∀ (d : ℕ), 0 < d → ∀ (g : E d → ℝ),
    (∀ x ∈ orth d, 0 < g x) →
    (∀ (a : ℝ), 0 < a → ∀ x ∈ orth d, g (a • x) = a * g x) →
    ConcaveOn ℝ (orth d) g → ContDiffOn ℝ ⊤ g (orth d) →
    ∀ (μ ν : Measure (E d)), IsFiniteMeasure μ → IsFiniteMeasure ν →
    μ (orth d)ᶜ = 0 → ν (orth d)ᶜ = 0 →
    (∀ k p, p ∈ orth d → moment g μ k p = moment g ν k p) → μ = ν := by sorry
end OMA.S_mo_86970
