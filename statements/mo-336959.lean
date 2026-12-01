import Mathlib

/-! # Limit of the sum of (-1)^(log log x)
Source: https://mathoverflow.net/questions/336959

Indexing by the number of terms, the upper summation endpoint is `n+1`.
-/
namespace OMA.S_mo_336959
open Filter
open scoped Topology

noncomputable def term (x : ℕ) : ℂ := Complex.exp (((Real.pi * Real.log (Real.log x) : ℝ) : ℂ) * Complex.I)

theorem main : ¬ ∃ L : ℂ, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, term (k+2)) atTop (𝓝 L) := by sorry
end OMA.S_mo_336959
