import Mathlib

namespace OMA.S_mo_256509

/-- Any k-by-r biclique in a bipartite graph lies entirely among left
vertices of degree at least r and right vertices of degree at least k.
Thus this degree filter can safely remove vertices before searching for a
hidden biclique. No runtime guarantee or randomness assumption is claimed.

Source: https://mathoverflow.net/questions/256509
Formalization: Both degree bounds for an explicitly given finite biclique. -/
theorem main : ∀ (M N k r : ℕ) (E : Fin M → Fin N → Prop)
    [∀ i j, Decidable (E i j)] (A : Finset (Fin M)) (B : Finset (Fin N)),
    A.card = k → B.card = r → (∀ i ∈ A, ∀ j ∈ B, E i j) →
    (∀ i ∈ A, r ≤ (Finset.univ.filter (fun j => E i j)).card) ∧
    (∀ j ∈ B, k ≤ (Finset.univ.filter (fun i => E i j)).card) := by
  sorry

end OMA.S_mo_256509