import Mathlib

/-!
# Euler series with milder divergence
[Source](https://mathoverflow.net/questions/198419)
-/

namespace OMA.S_mo_198419

theorem main :
    ∃ (S : Set ℕ) (γ₃ : ℝ),
      Filter.Tendsto
        (fun n : ℕ =>
          (∑ k ∈ Finset.Icc 1 n, S.indicator (fun m => (1 : ℝ) / m) k) -
            Real.log (Real.log (Real.log n)))
        Filter.atTop (nhds γ₃) := by
  sorry

end OMA.S_mo_198419
