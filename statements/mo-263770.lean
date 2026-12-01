import Mathlib
/-! # Change of generators and shortest product in groups
https://mathoverflow.net/questions/263770 -/
namespace OMA.S_mo_263770
variable {G : Type*} [Group G]
def Represents (B : Finset G) (x : G) (n : ℕ) : Prop :=
  ∃ w : List G, w.length = n ∧ (∀ a ∈ w, a ∈ B ∨ a⁻¹ ∈ B) ∧ w.prod = x
def Generates (B : Finset G) : Prop := ∀ x : G, ∃ n, Represents B x n
noncomputable def lengthOf (B : Finset G) (x : G) : ℕ := by
  classical
  exact if h : ∃ n, Represents B x n then Nat.find h else 0

theorem main : ∀ (G : Type*) [Group G] (B : Finset G), Generates B →
  ∃ f : ℕ → ℕ, ∀ B' : Finset G, Generates B' → ∀ b ∈ B,
    lengthOf B' b ≤ f (∑ x ∈ B', lengthOf B x) := by sorry
end OMA.S_mo_263770
