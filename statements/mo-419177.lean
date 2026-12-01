import Mathlib

open Filter

namespace OMA.S_mo_419177

/-- https://mathoverflow.net/questions/419177
The exponent conditions as written in the question are incompatible:
if f is eventually at most C x^c and x tends to infinity, then eventually
f ≤ x^(c+1). Thus f cannot exceed x^(c+1) infinitely often, while c+1>c.
This applies to x=log p along any unbounded sequence of primes and does not
assert an actual least-nonresidue bound. -/
theorem main : ∀ (x f : ℕ → ℝ) (c C : ℝ) (hx : Tendsto x atTop atTop) (hb : ∀ᶠ n in atTop, f n ≤ C * (x n)^c),
    ∀ᶠ n in atTop, f n ≤ (x n)^(c+1) := by
  sorry

end OMA.S_mo_419177
