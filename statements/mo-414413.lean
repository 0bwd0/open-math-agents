import Mathlib
/-! # Subgroup complemented by a double coset of a non-maximal subgroup
https://mathoverflow.net/questions/414413

A criterion on the local permutation action: in addition to double transitivity
on the blocks, every external point stabilizer in H must be transitive on H/K.
-/
namespace OMA.S_mo_414413

def ExteriorSingle {G : Type*} [Group G] (H J : Subgroup G) : Prop :=
  ∀ g ∉ H, ∀ x ∉ H, x ∈ DoubleCoset.doubleCoset g (J : Set G) J

def extStab {G : Type*} [Group G] (H K : Subgroup G) (g : G) : Subgroup H where
  carrier := {s | g⁻¹ * (s : G) * g ∈ K}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change g⁻¹ * ((a : G) * b) * g ∈ K
    convert K.mul_mem ha hb using 1 <;> group
  inv_mem' := by
    intro a ha
    change g⁻¹ * (a : G)⁻¹ * g ∈ K
    convert K.inv_mem ha using 1 <;> group

theorem main : ∀ (G : Type*) [Group G] (H K : Subgroup G), K < H → H < ⊤ →
    (ExteriorSingle H K ↔ ExteriorSingle H H ∧ ∀ g ∉ H,
      MulAction.IsPretransitive (extStab H K g) (H ⧸ K.subgroupOf H)) := by sorry
end OMA.S_mo_414413
