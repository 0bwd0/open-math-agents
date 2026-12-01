import Mathlib

/-! # Is there a relation between Projection formula and Verdier duality
https://mathoverflow.net/questions/252787

In the abstract derived-functor setting, fix the first tensor factor `F`.
The projection and duality isomorphisms, natural in the other argument,
correspond under the two pairs of six-operation adjunctions and closedness.
-/
namespace OMA.S_mo_252787
open CategoryTheory MonoidalCategory

theorem main : ∀ {X Y : Type*} [Category X] [Category Y]
    [MonoidalCategory X] [MonoidalCategory Y] [MonoidalClosed X] [MonoidalClosed Y]
    (pull : Y ⥤ X) (push lower : X ⥤ Y) (upper : Y ⥤ X),
    (pull ⊣ push) → (lower ⊣ upper) → ∀ F : X,
    Nonempty ((pull ⋙ tensorLeft F ⋙ lower) ≅ tensorLeft (lower.obj F)) ↔
    Nonempty ((upper ⋙ ihom F ⋙ push) ≅ ihom (lower.obj F)) := by sorry

end OMA.S_mo_252787
