import Mathlib

namespace OMA.S_mo_198982

/-- https://mathoverflow.net/questions/198982
For the elementary automaton that shifts each configuration by one site,
the time-periodic configurations are exactly the spatially periodic
binary sequences. The period is required to be positive. This classifies
one elementary rule, not all elementary cellular automata. -/
theorem main : ∀ (w : ℤ → Bool),
    let shift : (ℤ → Bool) → (ℤ → Bool) := fun f i => f (i+1)
    (∃ n : ℕ, 0 < n ∧ (shift^[n]) w = w) ↔
      (∃ n : ℕ, 0 < n ∧ ∀ i : ℤ, w (i+n) = w i) := by
  sorry

end OMA.S_mo_198982
