import Mathlib

namespace OMA.S_mo_116177

/-- The peak at angle zero in MathOverflow 116177 holds for every finite `n`
and every positive radius, with no asymptotics: the real part of each
logarithm is bounded by its value at the positive real point. The nonzero
hypothesis ensures all logarithms in the original expression are defined.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (n : ℕ) (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : ‖z‖ = r) (hne : ∀ i ∈ Finset.Icc 1 n, z^i + ((i-1 : ℕ) : ℂ) ≠ 0),
    (∑ i ∈ Finset.Icc 1 n, (Complex.log (z^i + ((i-1 : ℕ) : ℂ))).re) ≤
      ∑ i ∈ Finset.Icc 1 n, Real.log (r^i + ((i-1 : ℕ) : ℝ)) ∧
    (∑ i ∈ Finset.Icc 1 n, (Complex.log ((r : ℂ)^i + ((i-1 : ℕ) : ℂ))).re) =
      ∑ i ∈ Finset.Icc 1 n, Real.log (r^i + ((i-1 : ℕ) : ℝ)) := by
  sorry

end OMA.S_mo_116177
