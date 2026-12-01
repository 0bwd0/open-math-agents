import Mathlib

/-!
# Galois categories and the connected components functor
[Source](https://mathoverflow.net/questions/244375)
-/

namespace OMA.S_mo_244375

universe u v

open CategoryTheory

theorem main :
    (∀ (C : Type u) [Category.{v, u} C] [GaloisCategory C], FinitaryExtensive C) ∧
    (∃ (C : Type 1) (_ : Category.{0, 1} C) (_ : GaloisCategory C) (F : C ⥤ FintypeCat.{0})
      (_ : PreGaloisCategory.FiberFunctor F) (X : C),
      PreGaloisCategory.IsConnected X ∧ ¬ Subsingleton (F.obj X)) := by
  sorry

end OMA.S_mo_244375
