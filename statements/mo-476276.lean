import Mathlib

/-!
# Bounds for ground set of a Steiner system (inverse EKR style problem)

Source: https://mathoverflow.net/questions/476276

Counting the occurring `l`-subsets gives a binomial lower bound on the ground set.
-/
namespace OMA.S_mo_476276

theorem main :
    ∀ (α : Type) [DecidableEq α] (S : Finset α) (r k l : ℕ)
      (blocks : Fin r → Finset α),
      1 ≤ r → 1 ≤ l → l ≤ k →
      (∀ i, blocks i ⊆ S) →
      (∀ i, (blocks i).card = k) →
      (∀ i j (T : Finset α), T.card = l → T ⊆ blocks i → T ⊆ blocks j → i = j) →
      r * k.choose l ≤ S.card.choose l := by
  sorry

end OMA.S_mo_476276
