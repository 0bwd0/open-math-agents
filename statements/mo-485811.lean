import Mathlib

/-! # What graphs can arise as 1-skeletons of abstract polytopes?
https://mathoverflow.net/questions/485811

The universal realizability alternative, even restricted to finite connected simple graphs.
Ranks are shifted by one, so the least face has rank zero. Flags are maximal chains.
-/
namespace OMA.S_mo_485811

abbrev Flag {P : Type} [PartialOrder P] (C : Set P) : Prop := IsMaxChain (· ≤ ·) C

structure Realization (V : Type) (G : SimpleGraph V) where
  P : Type
  ord : PartialOrder P
  bounds : @BoundedOrder P ord.toLE
  height : ℕ
  rank : P → ℕ
  strictRank : StrictMono rank
  leastRank : rank ⊥ = 0
  greatestRank : rank ⊤ = height
  graded : ∀ C, Flag C → ∀ i ≤ height, ∃! x, x ∈ C ∧ rank x = i
  diamond : ∀ a b, a < b → rank b = rank a + 2 → ∃ x y, x ≠ y ∧
    ∀ z, (a < z ∧ z < b) ↔ z = x ∨ z = y
  strongFlags : ∀ C D, Flag C → Flag D → Relation.ReflTransGen
    (fun A B : Set P => Flag A ∧ Flag B ∧ C ∩ D ⊆ A ∧ C ∩ D ⊆ B ∧
      ∃ x ∈ A, ∃ y ∈ B, x ≠ y ∧ A \ {x} = B \ {y}) C D
  vertex : V ≃ {x : P // rank x = 1}
  edge : (↑G.edgeSet : Type) ≃ {x : P // rank x = 2}
  incident : ∀ v e, v ∈ e.val ↔ (vertex v).val ≤ (edge e).val

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    Nonempty (Realization V G) := by sorry
end OMA.S_mo_485811
