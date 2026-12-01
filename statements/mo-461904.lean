import Mathlib
/-! # Can this theory of dyadic rationals prove that multiplying by three is the same as summing thrice?
https://mathoverflow.net/questions/461904

A negative answer in the stronger form of a countermodel with standard natural-number sort.
The inclusion `i` identifies that sort with its image; standard induction there applies even to arbitrary predicates.
-/
namespace OMA.S_mo_461904
 theorem main : ∃ (Q : Type) (_ : AddCommGroup Q) (_ : LinearOrder Q) (i : ℕ → Q) (m : Q → Q → Q),
 i 0 = 0 ∧ (∀ a b, i (a+b) = i a + i b) ∧ (∀ a b, i a < i b ↔ a < b) ∧ 0 < i 1 ∧
 (∀ x y z : Q, x < y → x+z < y+z) ∧
 (∀ a b : ℕ, i a < i b ↔ i a ≠ i b ∧ ∃ c, i a + i c = i b) ∧
 (∀ x y, m x y = m y x) ∧ (∀ x y z, m (m x y) z = m x (m y z)) ∧
 (∀ x, m x (i 1) = x) ∧ (∀ a b, ∃ c, m (i a) (i b) = i c) ∧
 (∀ x, m x (i 2) = x+x) ∧ ∃ x, m x (i 3) ≠ x+x+x := by sorry
end OMA.S_mo_461904
