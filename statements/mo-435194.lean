import Mathlib

/-! # Different invariants of group actions from isomorphic subgroups
https://mathoverflow.net/questions/435194

Use centered coordinates on the hypercube, translating and rescaling each unit
interval to [-1,1]. The acting subgroup is represented on the displacement
vectors from the center. The fixed locus contains the origin, so its affine
dimension is the dimension of its linear span.
-/
namespace OMA.S_mo_435194

abbrev Space (n : ℕ) := Fin n → ℝ

def cube (n : ℕ) : Set (Space n) := {x | ∀ i, |x i| ≤ 1}

def fixedCube {n : ℕ} {H : Type} [Group H] (ρ : Representation ℝ H (Space n)) : Set (Space n) :=
  {x | x ∈ cube n ∧ ∀ h, ρ h x = x}

theorem main : ∀ (n : ℕ), 0 < n → ∀ (H : Type) [Group H] [Fintype H]
    (ρ : Representation ℝ H (Space n)), (∀ h, Set.MapsTo (ρ h) (cube n) (cube n)) →
    Submodule.span ℝ (fixedCube ρ) = ρ.invariants ∧
    (Module.finrank ℝ (Submodule.span ℝ (fixedCube ρ)) : ℝ) =
      (Nat.card H : ℝ)⁻¹ * ∑ h : H, ρ.character h := by sorry

end OMA.S_mo_435194
