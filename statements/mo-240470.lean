import Mathlib
/-! # Point stabilizers fixing all but one point
A permutation that fixes every point except possibly one is the identity.
Consequently, when m=n-1, the full symmetric group satisfies the abelian
pointwise-stabilizer condition in the question, giving tₙ₋₁,ₙ=n!.
Source: https://mathoverflow.net/questions/240470
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_240470
theorem main :
  (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (j : Fin n),
    (∀ i, i ≠ j → σ i=i) → σ=1) ∧
  (∀ n : ℕ, Fintype.card (Equiv.Perm (Fin n)) = n.factorial) := by sorry
end OMA.S_mo_240470