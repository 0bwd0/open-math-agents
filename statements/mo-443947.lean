import Mathlib
/-! # About the equivalence of two definitions of right Kan extension
https://mathoverflow.net/questions/443947 -/
namespace OMA.S_mo_443947
open CategoryTheory Limits
universe u
variable {I J : Type u} [SmallCategory I] [SmallCategory J]
abbrev res (f : I ⥤ J) := (Functor.whiskeringLeft Iᵒᵖ Jᵒᵖ (Type u)).obj f.op
abbrev leftD (f : I ⥤ J) (F : Iᵒᵖ ⥤ Type u) (j : J) := CostructuredArrow.proj (res f) F ⋙ (evaluation Jᵒᵖ (Type u)).obj (.op j)
abbrev rightD (f : I ⥤ J) (F : Iᵒᵖ ⥤ Type u) (j : J) := StructuredArrow.proj (.op j) f.op ⋙ F
 theorem main : ∀ (f : I ⥤ J) (F : Iᵒᵖ ⥤ Type u) (j : J), ∃ (s : Cocone (leftD f F j)) (t : Cone (rightD f F j)) (e : s.pt ≅ t.pt), Nonempty (IsColimit s) ∧ Nonempty (IsLimit t) ∧ ∀ (a : CostructuredArrow (res f) F) (b : StructuredArrow (.op j) f.op), s.ι.app a ≫ e.hom ≫ t.π.app b = a.left.map b.hom ≫ a.hom.app b.right := by sorry
end OMA.S_mo_443947
