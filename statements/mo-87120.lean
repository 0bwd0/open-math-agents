import Mathlib

/-! # When do coproducts commute with filtered projective limits?
https://mathoverflow.net/questions/87120

A class of examples: coframes as thin categories, and dually frames.
In a complete lattice category, limit is meet, colimit is join, and equality
of the two objects says precisely that the comparison arrow is invertible.
-/
namespace OMA.S_mo_87120
open CategoryTheory
universe u v w

theorem main :
    (∀ (L : Type u) [Order.Coframe L] (J : Type v) [Category.{w} J] [IsCofiltered J]
      (X Y : J ⥤ L), ((⨅ i, X.obj i) ⊔ (⨅ i, Y.obj i)) = ⨅ i, X.obj i ⊔ Y.obj i) ∧
    (∀ (L : Type u) [Order.Frame L] (J : Type v) [Category.{w} J] [IsFiltered J]
      (X Y : J ⥤ L), (⨆ i, X.obj i ⊓ Y.obj i) = (⨆ i, X.obj i) ⊓ (⨆ i, Y.obj i)) := by sorry

end OMA.S_mo_87120
