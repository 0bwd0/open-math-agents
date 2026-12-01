import Mathlib
/-! # About residually finite solvable groups
https://mathoverflow.net/questions/349714 -/
namespace OMA.S_mo_349714
universe u
structure Series (Q : Type u) [Group Q] (h : ℕ) where
  layer : ℕ → Subgroup Q
  first : layer 0 = ⊤
  last : layer h = ⊥
  normal : ∀ i, (layer i).Normal
  down : ∀ i < h, layer (i+1) ≤ layer i
def Series.Factor {Q : Type u} [Group Q] {h : ℕ} (s : Series Q h) (i : ℕ) : Type u :=
  letI := s.normal (i+1)
  (s.layer i) ⧸ ((s.layer (i+1)).subgroupOf (s.layer i))
instance Series.factorGroup {Q : Type u} [Group Q] {h : ℕ} (s : Series Q h) (i : ℕ) : Group (s.Factor i) := by
  dsimp [Series.Factor]
  letI := s.normal (i+1)
  infer_instance
def ResNil (A : Type u) [Group A] : Prop := ∀ x : A, x ≠ 1 → ∃ (B : Type u) (_ : Group B) (_ : Finite B) (_ : Group.IsNilpotent B) (f : A →* B), f x ≠ 1
theorem main : ∀ (G : Type u) [Group G] (h : ℕ),
  (∀ x : G, x ≠ 1 → ∃ (N : Subgroup G) (_ : N.Normal), x ∉ N ∧ Finite (G ⧸ N) ∧ Group.IsSolvable (G ⧸ N)) →
  (∀ (N : Subgroup G) [N.Normal], Finite (G ⧸ N) → Group.IsSolvable (G ⧸ N) ∧ ∃ s : Series (G ⧸ N) h, ∀ i < h, Group.IsNilpotent (s.Factor i)) →
  ∃ s : Series G h, (∀ i, (s.layer i).Characteristic) ∧ ∀ i < h, ResNil (s.Factor i) := by sorry
end OMA.S_mo_349714
