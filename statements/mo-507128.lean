import Mathlib

/-! # Embeddability order on Picard groups
https://mathoverflow.net/questions/507128
-/
namespace OMA.S_mo_507128

/-- An invertible proper ideal, with invertibility exhibited by an inverse
submodule in an overring (not necessarily the total quotient ring). -/
theorem main : ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R),
    (∀ r : R, r ∈ nonZeroDivisors R → IsUnit r) ∧
    ∃ (I : Ideal R), I ≠ ⊤ ∧ ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S),
      Function.Injective (algebraMap R S) ∧ ∃ J : Submodule R S,
        Submodule.map (Algebra.linearMap R S) I * J = 1 := by sorry
end OMA.S_mo_507128
