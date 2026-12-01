import Mathlib
/-! # Interlocking (weak) factorization systems
https://mathoverflow.net/questions/369270

A family of further examples: product posets regarded as thin categories.
`wfs` uses both lifting-class equalities; in a thin category every diagonal is unique.
-/
namespace OMA.S_mo_369270
variable {P : Type*} [PartialOrder P]
abbrev Arrows (P : Type*) [PartialOrder P] := P → P → Prop
/-- In a poset, a square exists exactly when its horizontal inequalities hold. -/
def lifts (a b c d : P) := a ≤ c → b ≤ d → b ≤ c
def wfs (L R : Arrows P) : Prop :=
  (∀ a b, a ≤ b → ∃ m, a ≤ m ∧ m ≤ b ∧ L a m ∧ R m b) ∧
  (∀ a b, a ≤ b → (L a b ↔ ∀ c d, c ≤ d → R c d → lifts a b c d)) ∧
  (∀ c d, c ≤ d → (R c d ↔ ∀ a b, a ≤ b → L a b → lifts a b c d))
/-- The explicit uniqueness condition for diagonals (morphisms are inequalities). -/
def fs (L R : Arrows P) : Prop := wfs L R ∧ ∀ a b c d, a ≤ b → c ≤ d → L a b → R c d → a ≤ c → b ≤ d → ∃! _h : b ≤ c, True
variable (A B : Type*) [PartialOrder A] [PartialOrder B]
def horiz : Arrows (A × B) := fun a b => a.2 = b.2
def vert : Arrows (A × B) := fun a b => a.1 = b.1
theorem main : wfs (horiz A B) (vert A B) ∧ fs (vert A B) (horiz A B) := by sorry
end OMA.S_mo_369270
