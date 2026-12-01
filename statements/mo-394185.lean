import Mathlib

/-!
# The abelian-normal-subgroup case

In a finite group, if N is abelian and normal, the maximum in the question
is attained at g=1: [ξ,y] belongs to N and hence commutes with every η∈N,
so every pair is counted at the identity. We compare counts instead of
normalized probabilities; both have the same positive denominator |N|².
The commutator convention is exactly the one in the question.

Source: https://mathoverflow.net/questions/394185
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_394185

open scoped commutatorElement

def bracket {G : Type*} [Group G] (a b : G) : G := ⁅a⁻¹,b⁻¹⁆

noncomputable def count {G : Type*} [Group G] [Fintype G] (N : Subgroup G) (y g : G) : ℕ := by
  classical
  exact (Finset.univ.filter (fun z : N × N => bracket (bracket ((z.1 : G)*g) y) (z.2 : G) = 1)).card

theorem main : ∀ (G : Type*) [Group G] [Fintype G] (N : Subgroup G) (y : G),
    (∀ a ∈ N, ∀ b ∈ N, a*b = b*a) →
    (∀ a ∈ N, ∀ g : G, g⁻¹*a*g ∈ N) →
    ∀ g : G, count N y g ≤ count N y 1 := by sorry

end OMA.S_mo_394185