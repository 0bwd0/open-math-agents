import Mathlib

/-!
# Base change and fppf sheafification
[Source](https://mathoverflow.net/questions/280343)
-/

namespace OMA.S_mo_280343

open CategoryTheory AlgebraicGeometry

universe u

theorem main : ∀ {S S' : Scheme.{u}} (f : S' ⟶ S)
    (F : (Over S)ᵒᵖ ⥤ Type (u + 1)),
    Nonempty
      ((presheafToSheaf (Scheme.fppfTopology.over S') (Type (u + 1))).obj
          ((Over.map f).op ⋙ F) ≅
        ((Over.map f).sheafPushforwardContinuous (Type (u + 1))
          (Scheme.fppfTopology.over S') (Scheme.fppfTopology.over S)).obj
          ((presheafToSheaf (Scheme.fppfTopology.over S) (Type (u + 1))).obj F)) := by
  sorry

end OMA.S_mo_280343
