import Mathlib

/-! # Cubic Directed Cayley graphs of 2-generated torsion-free groups
Source: https://mathoverflow.net/questions/239651
-/
namespace OMA.S_mo_239651

def Arc {G : Type} [Group G] (x y a b : G) : Prop :=
  a * b⁻¹ = x ∨ a * b⁻¹ = y ∨ a * b⁻¹ = x⁻¹ * y

def Adj {G : Type} [Group G] (x y a b : G) : Prop :=
  a ≠ b ∧ (Arc x y a b ∨ Arc x y b a)

theorem main : ∃ (G : Type) (_ : Group G),
    (∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) ∧ ¬ IsCyclic G ∧
    ∃ x y : G, Subgroup.closure ({x,y} : Set G) = ⊤ ∧
    ∃ S : Finset G, S.Nonempty ∧ ∀ a ∈ S,
      {b : G | b ∈ S ∧ Adj x y a b}.ncard = 3 := by sorry

end OMA.S_mo_239651
