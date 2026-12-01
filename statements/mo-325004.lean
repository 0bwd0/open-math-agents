import Mathlib

/-! # Factoring Finite Morphisms through Open Immersions
https://mathoverflow.net/questions/325004

We use the convention that a variety over a field is integral, separated and of finite type.
-/
namespace OMA.S_mo_325004
open AlgebraicGeometry CategoryTheory

theorem main : ∀ (k : Type) [Field k] (X Y Z : Scheme)
    [Nonempty X] [IsAffine X] [IsAffine Z] [IsIntegral Y] [IsIntegral Z]
    (p : Y ⟶ Spec (CommRingCat.of k)) (q : Z ⟶ Spec (CommRingCat.of k))
    [IsSeparated p] [IsSeparated q] [LocallyOfFiniteType p] [QuasiCompact p]
    [LocallyOfFiniteType q] [QuasiCompact q]
    (f : X ⟶ Y) (g : Y ⟶ Z), g ≫ q = p → IsOpenImmersion f → IsFinite (f ≫ g) → IsIso f := by sorry
end OMA.S_mo_325004
