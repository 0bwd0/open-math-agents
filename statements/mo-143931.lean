import Mathlib

namespace OMA.S_mo_143931

/-- Source: https://mathoverflow.net/questions/143931
For any deterministic predictor of the next bit from an n-bit history,
exactly 2^n of the 2^(n+1) history/next-bit pairs are predicted correctly.
This holds for arbitrary predictors, including finite-state predictors, but
it is a finite uniform-counting statement, not a construction of one infinite
sequence with the desired limiting behavior. -/
theorem main : ∀ (n : ℕ) (predict : (Fin n → Bool) → Bool),
    Fintype.card {p : (Fin n → Bool) × Bool // predict p.1 = p.2} = 2^n ∧
    Fintype.card ((Fin n → Bool) × Bool) = 2^(n+1) := by
  sorry

end OMA.S_mo_143931
