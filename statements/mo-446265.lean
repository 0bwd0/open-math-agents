import Mathlib

/-! # How much information can we extract about such a group?

https://mathoverflow.net/questions/446265

The class specified by the order condition on all positive triples is empty.
-/

namespace OMA.S_mo_446265

theorem main : ∀ (G : Type*) [Group G],
    ¬ (∀ m n r : ℕ, 0 < m → 0 < n → 0 < r →
      ∃ g h : G, orderOf g = m ∧ orderOf h = n ∧ orderOf (g * h) = r) := by sorry

end OMA.S_mo_446265
