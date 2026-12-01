import Mathlib

/-! # Structure of well-ordered commutative monoids
https://mathoverflow.net/questions/468796

Criterion for the non-Archimedean case: a lexicographically ordered free
submonoid on two generators whose smaller generator is least positive in M.
-/
namespace OMA.S_mo_468796

theorem main : ∀ (M : Type*) [AddCommMonoid M] [LinearOrder M]
    [IsWellOrder M (· < ·)] [IsOrderedCancelAddMonoid M],
    (∀ x : M, 0 ≤ x) → (¬ Archimedean M ↔
    ∃ f : (ℕ × ℕ) →+ M, Function.Injective f ∧
      IsLeast {x : M | 0 < x} (f (0, 1)) ∧
      ∀ p q : ℕ × ℕ, f p < f q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) := by sorry

end OMA.S_mo_468796
