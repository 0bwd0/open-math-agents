import Mathlib

/-! # A p-group with special property on one maximal abelian subgroup
https://mathoverflow.net/questions/267090

Partial characterization: an abelian subgroup of index p in a nonabelian finite
p-group is maximal abelian, and every element outside it has the required property.
-/
namespace OMA.S_mo_267090

def AbelianSub {G : Type*} [Group G] (A : Subgroup G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a * b = b * a

theorem main : ∀ (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G],
    IsPGroup p G → (∃ u v : G, u * v ≠ v * u) →
    ∀ A : Subgroup G, AbelianSub A → A.index = p →
    (∀ B : Subgroup G, A ≤ B → AbelianSub B → B = A) ∧
    (∃ x : G, x ∉ A) ∧
    ∀ x : G, x ∉ A → x ∈ Subgroup.normalizer (A : Set G) ∧
      ∀ a ∈ A, a ∉ Subgroup.center G → x * a ≠ a * x := by sorry

end OMA.S_mo_267090
