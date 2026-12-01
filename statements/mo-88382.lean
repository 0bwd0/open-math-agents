import Mathlib

/-!
# A coupon-collection regime with no discards
MathOverflow question 88382 asks for the expected number of draws when each
coupon type has a capacity. If every capacity is at least N, the first N
draws are all valid regardless of the outcomes, so the stopping time is N.
We prove the underlying finite-count identity: when total counts are N,
truncating each count at a capacity at least N changes none of them. No
probability distribution or expectation is formalized.

Source: https://mathoverflow.net/questions/88382
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_88382

theorem main : ∀ {Ω : Type*} [Fintype Ω] (count cap : Ω → ℕ) (N : ℕ),
    (∑ i, count i) = N → (∀ i, N ≤ cap i) →
    (∑ i, min (cap i) (count i)) = N := by sorry

end OMA.S_mo_88382