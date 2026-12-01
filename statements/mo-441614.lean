import Mathlib

/-!
# Idempotent completion, and proving the category of pre-sheaves is idempotent complete
Source: https://mathoverflow.net/questions/441614
-/
namespace OMA.S_mo_441614

open CategoryTheory CategoryTheory.Idempotents
universe u v w

theorem main : ∀ (C : Type u) [Category.{v} C],
    IsIdempotentComplete (Cᵒᵖ ⥤ Type w) ∧ IsIdempotentComplete (Karoubi C) := by sorry

end OMA.S_mo_441614
