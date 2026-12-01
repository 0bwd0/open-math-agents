import Mathlib

/-! # Rowmotion of matroids
https://mathoverflow.net/questions/426940

The two-matroids are exactly the families of minimal sets meeting every
hyperplane (maximal nonspanning set) of a matroid on the given ground set.
-/
namespace OMA.S_mo_426940

variable {α : Type*}

def row (A : Set (Set α)) : Set (Set α) :=
  {S | Minimal (fun T => ¬ ∃ U ∈ A, T ⊆ U) S}

def Blocks (N : Matroid α) (S : Set α) : Prop :=
  ∀ H, Maximal (fun T => ¬ N.Spanning T) H → (S ∩ H).Nonempty

theorem main : ∀ (α : Type*) [Finite α] (A : Set (Set α)),
    (∃ M : Matroid α, M.E = Set.univ ∧ A = row (row {B | M.IsBase B})) ↔
    (∃ N : Matroid α, N.E = Set.univ ∧ A = {S | Minimal (Blocks N) S}) := by sorry

end OMA.S_mo_426940
