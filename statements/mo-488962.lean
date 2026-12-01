import Mathlib

/-! # Bijective voxel surface compression
https://mathoverflow.net/questions/488962 -/
namespace OMA.S_mo_488962

abbrev Voxel := Fin 3 → Fin 4

def sameLine (i : Fin 3) (p q : Voxel) : Prop :=
  ∀ j, j ≠ i → p j = q j

noncomputable def surface (s : Finset Voxel) : Finset Voxel := by
  classical
  exact s.filter (fun p => ∃ i : Fin 3,
    (∀ q ∈ s, sameLine i p q → p i ≤ q i) ∨
    (∀ q ∈ s, sameLine i p q → q i ≤ p i))

theorem main : Nat.card (Set.range surface) = 2 ^ 32 := by sorry

end OMA.S_mo_488962
