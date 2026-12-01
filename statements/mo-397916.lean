import Mathlib
/-! # Torsors are geometric quotients
https://mathoverflow.net/questions/397916

Use the functor of points: a regular function on an open subscheme is a morphism
from it to the affine line. We give descent on every base change (in particular
on every open), even for morphisms to an arbitrary target scheme. The maps `p`
and `a` on the action space are projection and action, respectively.
-/
namespace OMA.S_mo_397916
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
theorem main : ∀ {X P D : Scheme.{u}} (f : P ⟶ X) [Flat f] [Surjective f] [LocallyOfFiniteType f] [QuasiCompact f]
    (p a : D ⟶ P) (h : p ≫ f = a ≫ f) [IsIso (pullback.lift p a h)]
    {U : Scheme.{u}} (j : U ⟶ X) {Z : Scheme.{u}} (s : pullback f j ⟶ Z),
    (∀ (T : Scheme.{u}) (d : T ⟶ D) (b c : T ⟶ pullback f j),
      b ≫ pullback.fst f j = d ≫ p → c ≫ pullback.fst f j = d ≫ a →
      b ≫ pullback.snd f j = c ≫ pullback.snd f j → b ≫ s = c ≫ s) ↔
    ∃! t : U ⟶ Z, pullback.snd f j ≫ t = s := by sorry
end OMA.S_mo_397916
