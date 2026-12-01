import Mathlib

/-!
# Extracting the leading coefficient of two real powers
For the question on sums of noninteger powers, in the two-term case with
real exponents a < b, dividing by x^a and letting x decrease to zero
recovers the leading coefficient c. This does not treat infinitely many
terms or recovery of the exponents themselves.
Source: https://mathoverflow.net/questions/248252
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_248252
open Filter
open scoped Topology

theorem main : ∀ a b c d : ℝ, a < b →
    Tendsto (fun x : ℝ => (c*Real.rpow x a + d*Real.rpow x b) / Real.rpow x a)
      (𝓝[>] 0) (𝓝 c) := by sorry
end OMA.S_mo_248252