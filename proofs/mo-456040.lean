import OMAStatements.S_mo_456040
import Mathlib
open CategoryTheory OMA.S_mo_456040

private def chainEquiv (P : Type*) [Preorder P] (n : ℕ) : ComposableArrows P n ≃ (Fin (n+1) →o P) where
  toFun F := ⟨F.obj, fun _ _ h => leOfHom (F.map (homOfLE h))⟩
  invFun c := { obj := c, map := fun f => homOfLE (c.monotone (leOfHom f)) }
  left_inv F := CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)
  right_inv c := rfl

theorem OMA.solution : type_of% @OMA.S_mo_456040.main := by
  intro P inst
  let e : nerve P ≅ chains P := NatIso.ofComponents (fun X => (chainEquiv P X.unop.len).toIso) (by intros; rfl)
  exact ⟨⟨e⟩, ⟨TopCat.homeoOfIso (SSet.toTop.mapIso e)⟩⟩
