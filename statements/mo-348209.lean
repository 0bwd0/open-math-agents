import Mathlib

namespace OMA.S_mo_348209

/-- Source: https://mathoverflow.net/questions/348209
When Ext dimensions vanish in degrees at least two, the Euler-trivial
condition is equivalent to vanishing of the degree-one Ext dimension. The
statement proves this arithmetic for arbitrary dimension sequences and all
finite truncations; identifying those dimensions with Ext groups is not
formalized. It covers the hereditary/global-dimension-at-most-one case only. -/
theorem main : ∀ (d : ℕ → ℕ), (∀ i, 2 ≤ i → d i = 0) → ∀ N, 2 ≤ N →
    ((∑ i ∈ Finset.range N, (-1 : ℤ)^i * (d i : ℤ)) = d 0 ↔ d 1 = 0) := by
  sorry

end OMA.S_mo_348209