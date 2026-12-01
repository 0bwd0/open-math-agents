import Mathlib
/-! # Relationship between two types of partition functions
https://mathoverflow.net/questions/459063
-/
namespace OMA.S_mo_459063
/-- Unordered factorizations, with units omitted. -/
def Factors (m : ℕ) := {s : Multiset ℕ // s.prod = m ∧ ∀ x ∈ s, 1 < x}
/-- Choices of the factors outside the positive powers of b, leaving b^j. -/
def Rest (b m j : ℕ) := {s : Multiset ℕ // s.prod * b^j = m ∧ ∀ x ∈ s, 1 < x ∧ ¬ ∃ i : ℕ, x = b^i}
theorem main : ∀ b m : ℕ, 1 < b → 0 < m → Nat.card (Factors m) = ∑ j : Fin (m+1), Nat.card (Rest b m j) * Nat.card (Nat.Partition j.val) := by sorry
end OMA.S_mo_459063
