import Mathlib

/-! # Can lattice join be an element of residuated pair?
Source: https://mathoverflow.net/questions/51819

We use the partial order (non-strict comparison) for Galois connections. The edit about meet is addressed both existentially and as a universality question.
-/
namespace OMA.S_mo_51819

def HasResidual {L : Type*} [Lattice L] (op : L → L → L) : Prop :=
  ∃ r : L → L → L, ∀ x y z : L, op x y ≤ z ↔ x ≤ r y z

theorem main :
    (∀ (L : Type*) [Lattice L] [Nontrivial L], ¬ HasResidual (fun x y : L => x ⊔ y)) ∧
    HasResidual (fun x y : Bool => x ⊓ y) ∧
    ¬ HasResidual (fun x y : ℕ => x ⊓ y) := by sorry

end OMA.S_mo_51819
