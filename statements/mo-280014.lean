import Mathlib

namespace OMA.S_mo_280014

/-- https://mathoverflow.net/questions/280014
Every finite family of nonempty finite sets has an inclusion-minimal
hitting set. No restriction on pairwise intersections is needed. This
settles the finite-family case only; it does not assert the corresponding
claim for infinite families. -/
theorem main : ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)) (hne : ∀ L ∈ F, L.Nonempty),
    ∃ M : Finset α,
      (∀ L ∈ F, ∃ x ∈ M, x ∈ L) ∧
      (∀ x ∈ M, ¬ (∀ L ∈ F, ∃ y ∈ M.erase x, y ∈ L)) := by
  sorry

end OMA.S_mo_280014
