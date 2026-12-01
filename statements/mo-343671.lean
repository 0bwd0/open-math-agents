import Mathlib
/-! # Alternating series of arithmetic function values
https://mathoverflow.net/questions/343671

From the Hardy–Wright large values of the sum of divisors, deduce an omega bound for the normalized error. -/
namespace OMA.S_mo_343671
noncomputable def sigma (n : ℕ) : ℝ := ∑ d ∈ n.divisors, (d : ℝ)
noncomputable def A (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, (-1 : ℝ)^(j+1) * sigma (j+1)
noncomputable def c : ℝ := Real.pi ^ 2 / 48
noncomputable def R (n : ℕ) : ℝ := (A n - c * (n : ℝ)^2) / n
noncomputable def L (n : ℕ) : ℝ := Real.log (Real.log (n : ℝ))
theorem main : (∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, ∃ n ≥ N, K * (n : ℝ) * L n < sigma n) →
  ∃ k : ℝ, 0 < k ∧ ∀ N : ℕ, ∃ n ≥ N, k * L n ≤ |R n| := by sorry
end OMA.S_mo_343671
