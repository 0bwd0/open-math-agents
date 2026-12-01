import Mathlib
/-! # Conditions for Isomorphism Classes of Objects in Category to Be Sets
https://mathoverflow.net/questions/248550

A criterion in terms of the core groupoid: its source fibers (isomorphisms with
fixed source and arbitrary target) must be small. Smallness is relative to the
same universe used for local smallness. This concerns each actual class of
objects, not a choice of one representative per class.
-/
namespace OMA.S_mo_248550
open CategoryTheory CategoryTheory.Limits
universe w v u
theorem main : ∀ (C : Type u) [Category.{v} C] [LocallySmall.{w} C] [HasPullbacks C],
    (∀ X : C, Small.{w} {Y : C // Nonempty (X ≅ Y)}) ↔
    (∀ X : C, Small.{w} (Σ Y : C, X ≅ Y)) := by sorry
end OMA.S_mo_248550
