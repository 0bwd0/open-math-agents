import Mathlib

/-! # Does Tychonov's theorem directly imply Zorn's lemma?
https://mathoverflow.net/questions/434913
-/

namespace OMA.S_mo_434913
universe u

theorem main : (∀ (ι : Type u) (X : ι → Type u) [t : ∀ i, TopologicalSpace (X i)],
    (∀ i, IsCompact (Set.univ : Set (X i))) → IsCompact (Set.univ : Set (∀ i, X i))) →
    ∀ (P : Type u) [PartialOrder P],
    (∀ c : Set P, IsChain (· ≤ ·) c → ∃ b, ∀ x ∈ c, x ≤ b) → ∃ m : P, IsMax m := by sorry
end OMA.S_mo_434913
