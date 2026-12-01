import Mathlib

/-! # Existence theorem for symmetric nondegenerate forms over a ring
https://mathoverflow.net/questions/372590

A rank-one criterion: for a nonzero finitely generated ideal of a domain,
self-duality is necessary and sufficient, with no symmetry constraint on the
isomorphism in the criterion. The ideal need not be principal.
-/
namespace OMA.S_mo_372590

theorem main : ∀ (R : Type*) [CommRing R] [IsDomain R] (I : Ideal R),
    I ≠ ⊥ → I.FG →
    ((∃ B : I →ₗ[R] Module.Dual R I,
      (∀ x y : I, B x y = B y x) ∧ Function.Bijective B) ↔
     Nonempty (I ≃ₗ[R] Module.Dual R I)) := by sorry

end OMA.S_mo_372590
