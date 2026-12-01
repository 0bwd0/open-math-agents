import Mathlib
/-! # Retractions of Yoneda are reflectors, i.e., left adjoints?
https://mathoverflow.net/questions/191677

We take small sets in `Type` and allow the objects of the locally small category to live one universe higher.
-/
namespace OMA.S_mo_191677
open CategoryTheory
theorem main : ∀ (C : Type 1) [Category.{0} C] (F : (Cᵒᵖ ⥤ Type) ⥤ C), Nonempty (yoneda ⋙ F ≅ 𝟭 C) → Nonempty (F ⊣ yoneda) := by sorry
end OMA.S_mo_191677
