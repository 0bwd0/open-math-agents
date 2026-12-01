import OMAStatements.S_mo_498219
import Mathlib
open MvPolynomial OMA.S_mo_498219

theorem OMA.solution : type_of% @OMA.S_mo_498219.main := by
  intro K _ n hn I hI s hs hfin hzero hvan hlev hsym
  have ht : piece I s ≤ socle I := by
    rintro a ⟨p, hp, rfl⟩ j
    have hm : X j * p ∈ homogeneousSubmodule (Fin n) K (s+1) := by
      rw [Nat.add_comm s 1]
      exact (isHomogeneous_X K j).mul hp
    have hv : (Ideal.Quotient.mkₐ K I) (X j * p) ∈ piece I (s+1) := ⟨_, hm, rfl⟩
    rw [hvan _ (by omega)] at hv
    simpa using hv
  rw [le_antisymm hlev ht, hsym s le_rfl, Nat.sub_self, hzero]
