import Mathlib

/-!
# Assymptotics of a Selberg type integral
[Source](https://mathoverflow.net/questions/209086)
-/

namespace OMA.S_mo_209086

/-- The Selberg-type integral
`∫_{ℝ^N} exp(-|x|^2) ∏_{1 ≤ i < j ≤ N} sinh(|x_i - x_j|) dx`. -/
noncomputable def selbergIntegral (N : ℕ) : ℝ :=
  ∫ x : Fin N → ℝ, Real.exp (- ∑ i : Fin N, (x i) ^ 2) *
    ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |x i - x j|

theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      0 < selbergIntegral N ∧
      |Real.log (selbergIntegral N) -
        ((N : ℝ) ^ 3 / 12 - Real.log 2 / 2 * (N : ℝ) ^ 2 + (N : ℝ) * Real.log (N : ℝ))| ≤
        C * (N : ℝ) := by
  sorry

end OMA.S_mo_209086
