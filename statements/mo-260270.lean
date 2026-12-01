import Mathlib

/-! # Question about 2-local subgroups in finite groups
https://mathoverflow.net/questions/260270
-/

namespace OMA.S_mo_260270

/-- The union of normalizers, with the index family specified by `allowed`. -/
def cover (G : Type*) [Group G] (allowed : Subgroup G → Prop) : Set G :=
  {g | ∃ P : Subgroup G, allowed P ∧ IsPGroup 2 P ∧ g ∈ Subgroup.normalizer (P : Set G)}

/-- A nonempty clique in the commuting graph of involutions, fixed setwise by conjugation. -/
def fixesClique {G : Type*} [Group G] (g : G) : Prop :=
  ∃ s : Set G, s.Nonempty ∧ (∀ x ∈ s, x ≠ 1 ∧ x ^ 2 = 1) ∧
    (∀ x ∈ s, ∀ y ∈ s, Commute x y) ∧ (MulAut.conj g) '' s = s

theorem main : ∀ (G : Type*) [Group G] [Finite G],
    cover G (fun _ => True) = Set.univ ∧
    (cover G (fun P => P ≠ ⊥) ≠ Set.univ ↔ ∃ g : G, ¬ fixesClique g) := by sorry

end OMA.S_mo_260270
