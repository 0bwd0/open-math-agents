import Mathlib

/-!
# Does the category of rings embed fully faithfully into the category of $\mathbb{F}_{1}$-algebras?
[Source](https://mathoverflow.net/questions/401643)
-/

namespace OMA.S_mo_401643

open CategoryTheory

/-- The category of $\mathbb{F}_1$-algebras (commutative monoids with zero and
`MonoidWithZeroHom` morphisms). -/
structure CommMonWithZeroCat : Type 1 where
  carrier : Type
  [str : CommMonoidWithZero carrier]

instance (M : CommMonWithZeroCat) : CommMonoidWithZero M.carrier := M.str

instance : CategoryTheory.Category CommMonWithZeroCat where
  Hom A B := A.carrier →*₀ B.carrier
  id A := MonoidWithZeroHom.id A.carrier
  comp f g := g.comp f

theorem main :
    (¬ ∃ (F : CommRingCat.{0} ⥤ CommMonWithZeroCat), F.Full ∧ F.Faithful) ∧
    (¬ ∃ (G : CommSemiRingCat.{0} ⥤ CommMonWithZeroCat), G.Full ∧ G.Faithful) := by
  sorry

end OMA.S_mo_401643
