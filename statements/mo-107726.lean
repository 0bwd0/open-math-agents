import Mathlib

/-! # How many more join-irreducibles can there be in a sub join-semilattice of a finite lattice?
https://mathoverflow.net/questions/107726

Bounds for Boolean lattices. For the upper bound we display the last two Boolean coordinates separately. -/
namespace OMA.S_mo_107726

variable {α : Type*} [SemilatticeSup α] [OrderBot α]

def Closed (S : Finset α) : Prop := ⊥ ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a ⊔ b ∈ S

noncomputable def J (S : Finset α) : Finset α := by
  classical
  exact S.filter (fun a => a ≠ ⊥ ∧ ∀ b ∈ S, ∀ c ∈ S, b ⊔ c = a → b = a ∨ c = a)

theorem main : (∀ (n k : ℕ), 0 < k → k ≤ n →
    ∃ S : Finset (Finset (Fin n)), Closed S ∧ n.choose k ≤ (J S).card) ∧
    (∀ (n : ℕ) (S : Finset (Finset (Fin n) × Bool × Bool)), Closed S →
      (J S).card ≤ 3 * 2^n) := by sorry

end OMA.S_mo_107726
