import Mathlib

/-! # Applying Lemma 2.12 of Deligne/Milne to an irreducible representation
https://mathoverflow.net/questions/184499
-/
namespace OMA.S_mo_184499

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

def Irreducible (ρ : Representation k G V) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule k V, (∀ g : G, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤

/-- In Hom from the underlying vector space to the representation, the action is on the output only. -/
def Stable (ρ : Representation k G V) (P : Submodule k (Module.End k V)) : Prop :=
  ∀ g : G, ∀ f ∈ P, (ρ g) * f ∈ P

theorem main :
    (∀ (k G V : Type*) [Field k] [Group G] [Finite G] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] (ρ : Representation k G V),
      IsLeast {P : Submodule k (Module.End k V) | Stable ρ P ∧ 1 ∈ P}
        (Submodule.span k (Set.range ρ))) ∧
    (∃ (G : Type) (_ : Group G) (_ : Finite G) (ρ : Representation ℝ G ℂ),
      Irreducible ρ ∧ ∃ P : Submodule ℝ (Module.End ℝ ℂ), Stable ρ P ∧ 1 ∈ P ∧ P ≠ ⊤) := by sorry

end OMA.S_mo_184499
