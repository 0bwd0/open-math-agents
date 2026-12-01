import Mathlib

namespace OMA.S_mo_78556

/-- https://mathoverflow.net/questions/78556
For the commutator word w(a,b)=aba⁻¹b⁻¹, the solutions h are exactly
the centralizer of g. The displayed formula counts them exactly from the
cycle lengths of g, including fixed points via n minus the sum of the
nontrivial cycle lengths. It applies to every permutation, not only the
large-order examples in the question. -/
theorem main : ∀ (n : ℕ) (g : Equiv.Perm (Fin n)),
    Nat.card (Subgroup.centralizer ({g} : Set (Equiv.Perm (Fin n)))) =
      Nat.factorial (n - g.cycleType.sum) * g.cycleType.prod *
        (∏ k ∈ g.cycleType.toFinset, Nat.factorial (g.cycleType.count k)) := by
  sorry

end OMA.S_mo_78556
