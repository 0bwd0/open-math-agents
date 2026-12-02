import Mathlib

/-!
# A Gaussian expectation with Rademacher signs

Source: https://mathoverflow.net/questions/353354 (CC BY-SA 4.0)
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The conjecture is a uniform upper smallness bound on the displayed Gaussian
expectation after subtracting one, under the corrected hypothesis γ²d ≤ 1.
The expectation in the signs is taken before squaring, as clarified in
the comments. We express smallness by requiring Φ ≤ ε when nγ⁴d is
sufficiently small in terms of ε.
-/

namespace OMA.S_mo_353354

open MeasureTheory ProbabilityTheory

/-- The expected product for a uniform sign vector shared by the n Gaussian samples. -/
noncomputable def signAverage (d n : ℕ) (γ : ℝ) (x : Fin n × Fin d → ℝ) : ℝ :=
  (∑ z : Fin d → Bool,
    ∏ j : Fin n, (1 + γ * ∑ i : Fin d, x (j, i) * (if z i then 1 else -1))) /
    (2 : ℝ) ^ d

/-- Φ(γ,d,n) with independent standard real Gaussian coordinates. -/
noncomputable def phi (d n : ℕ) (γ : ℝ) : ℝ :=
  -1 + Real.exp ((n : ℝ) * γ ^ 2 * d / 2) *
    ∫ x, (signAverage d n γ x) ^ 2 /
      (∏ i : Fin d, Real.cosh (γ * ∑ j : Fin n, x (j, i)))
      ∂Measure.pi (fun _ : Fin n × Fin d => gaussianReal 0 1)

/-- The corrected expression is uniformly small from above when nγ⁴d is small. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d n : ℕ) (γ : ℝ), 0 < d → 0 < n → 0 < γ → γ ≤ 1 →
        γ ^ 2 * d ≤ 1 → (n : ℝ) * γ ^ 4 * d ≤ δ → phi d n γ ≤ ε := by
  sorry

end OMA.S_mo_353354
