import Mathlib
/-! # The cofinality of the pointwise product for uncountable cardinals
https://mathoverflow.net/questions/221236

A countable-block evaluation, applying in particular to uncountable strong limit
cardinals of countable cofinality. All tests on subsets of the individual
blocks together fit in the full index set.
-/
namespace OMA.S_mo_221236
open Cardinal
theorem main : ∀ (A : ℕ → Type), ℵ₀ < #(Sigma A) → #(ℕ → ℕ) ≤ #(Sigma A) →
    #(Σ n, (Set (A n) → ℕ)) ≤ #(Sigma A) →
    Order.cof (Sigma A → ℕ) = 2 ^ #(Sigma A) := by sorry
end OMA.S_mo_221236
