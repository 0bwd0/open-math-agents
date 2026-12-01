import Mathlib

/-! # Asymmetric power-sum equation with unequal cardinalities
https://mathoverflow.net/questions/510933

A construction for arbitrarily large exponents: at `n = 2^k` there are
solutions even with distinct positive integer bases and no shared terms.
-/
namespace OMA.S_mo_510933

theorem main : ∀ k : ℕ, 2 ≤ k → ∃ A B : Finset ℕ,
    A.card = 2^k ∧ B.card = 2^k - 1 ∧ 0 ∉ A ∧ 0 ∉ B ∧ Disjoint A B ∧
    ∑ x ∈ A, x^k = ∑ x ∈ B, x^k := by sorry

end OMA.S_mo_510933
