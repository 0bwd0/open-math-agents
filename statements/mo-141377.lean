import Mathlib

/-! # A problem in Galois Geometry
https://mathoverflow.net/questions/141377

A guaranteed lower bound on the size of a distance-separated subfamily.
-/
namespace OMA.S_mo_141377

abbrev Word (n : ℕ) := Fin n → ZMod 2

def separated {n : ℕ} (r : ℕ) (T : Finset (Word n)) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → r ≤ hammingDist x y

theorem main : ∀ (p k w N : ℕ), Nat.Prime p → 1 ≤ k → 2 ≤ w →
    ∀ S : Finset (Word (p^k)), S.card = N →
    (∀ x ∈ S, hammingDist x 0 = w^k) →
    (∀ x ∈ S, (S.filter (fun y => y ≠ x ∧ hammingDist x y < 2*w^k)).card =
      (2*w-1)^k-1) →
    ∃ T ⊆ S, separated (2*w^k) T ∧ N ≤ T.card * (2*w-1)^k := by sorry

end OMA.S_mo_141377
