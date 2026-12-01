import Mathlib

/-! # Extensions of p-adic number fields
https://mathoverflow.net/questions/458265

We use the profinite splitting formulation: a lift of arithmetic Frobenius
in a profinite quotient onto the completed integers determines a section.
-/
namespace OMA.S_mo_458265
open CategoryTheory
abbrev Zgrp := GrpCat.of (Multiplicative ℤ)
noncomputable abbrev Zhat := ProfiniteGrp.profiniteCompletion.obj Zgrp
noncomputable def frob : Zhat :=
  ProfiniteGrp.ProfiniteCompletion.adjunction.unit.app Zgrp (Multiplicative.ofAdd (1 : ℤ))

theorem main : ∀ (G : ProfiniteGrp) (q : G ⟶ Zhat), Function.Surjective q →
    ∀ g : G, q g = frob → ∃! s : Zhat ⟶ G, s ≫ q = 𝟙 Zhat ∧ s frob = g := by sorry
end OMA.S_mo_458265
