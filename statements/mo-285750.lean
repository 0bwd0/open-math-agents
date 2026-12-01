import Mathlib

/-!
# Connection between Gauss's lemma and Zolotarev's lemma
[Source](https://mathoverflow.net/questions/285750)
-/

namespace OMA.S_mo_285750

/-- A partition `A ∪ B = Fin n` (with `Disjoint A B`) is an indicator partition for a subgroup
`G ≤ Equiv.Perm (Fin n)` if for every `σ ∈ G`, the parity of `|(σ '' A) ∩ B|` equals `sign σ`. -/
def IsIndicatorPartition {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (A B : Finset (Fin n)) : Prop :=
  Disjoint A B ∧ A ∪ B = Finset.univ ∧
    ∀ σ ∈ G, (-1 : ℤˣ) ^ (A.image σ ∩ B).card = Equiv.Perm.sign σ

theorem main :
    (∀ n : ℕ, (∃ A B : Finset (Fin n), IsIndicatorPartition ⊤ A B) ↔ n ≤ 2) ∧
    (∀ (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin n)),
      τ * τ = 1 → (∀ x, τ x ≠ x) → (∀ σ ∈ G, σ * τ = τ * σ) →
      ∃ A B : Finset (Fin n), IsIndicatorPartition G A B) := by
  sorry

end OMA.S_mo_285750
