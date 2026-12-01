import Mathlib

namespace OMA.S_mo_41520

/-- https://mathoverflow.net/questions/41520
For a finite spin system, assume a permutation of configurations preserves
the interaction energy E and reverses the total magnetization M. Then the
partition function has zero field derivative at h=0. Global spin flip
has these properties for the zero-field Ising model on any finite graph.
This exact special case makes no complexity claim for general parameters. -/
theorem main : ∀ (S : Type) [Fintype S] (σ : Equiv.Perm S) (E M : S → ℝ) (hE : ∀ s, E (σ s) = E s) (hM : ∀ s, M (σ s) = -M s),
    HasDerivAt (fun h : ℝ => ∑ s, Real.exp (E s + h * M s)) 0 0 := by
  sorry

end OMA.S_mo_41520
