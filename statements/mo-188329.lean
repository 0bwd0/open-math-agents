import Mathlib

/-!
# Affine communication lemma and finite limits in the category of rings
[Source](https://mathoverflow.net/questions/188329)

We resolve whether each property listed in the question — reducedness, noetherianness,
finite-type $A$-algebra, and finite $A$-module — is preserved by finite limits (in particular,
fiber products / pullbacks) in the category of commutative rings or commutative $A$-algebras:
1. Reducedness is preserved by arbitrary (hence finite) limits in `CommRingCat`.
2. Noetherianness is not preserved by pullbacks in `CommRingCat`.
3. Being a finitely generated $A$-algebra (`Algebra.FiniteType`) is not preserved by pullbacks
   in `CommAlgCat A`, even over a Noetherian base.
4. Being a finitely generated $A$-module (`Module.Finite`) is preserved by finite limits in
   `CommAlgCat A` when $A$ is Noetherian, but fails for pullbacks over a general commutative ring $A$.
-/

namespace OMA.S_mo_188329

open CategoryTheory

theorem main :
    (∀ {J : Type} [SmallCategory J] (F : J ⥤ CommRingCat.{0})
      (c : Limits.Cone F), Limits.IsLimit c →
      (∀ j, IsReduced (F.obj j)) → IsReduced c.pt) ∧
    (∃ (R₁ R₂ R₃ : CommRingCat.{0}) (f : R₁ ⟶ R₃) (g : R₂ ⟶ R₃),
      IsNoetherianRing R₁ ∧ IsNoetherianRing R₂ ∧ IsNoetherianRing R₃ ∧
      ¬ IsNoetherianRing ↑(Limits.pullback f g)) ∧
    (∃ (A : Type) (_ : CommRing A) (_ : IsNoetherianRing A)
      (R₁ R₂ R₃ : CommAlgCat.{0} A) (f : R₁ ⟶ R₃) (g : R₂ ⟶ R₃)
      (c : Limits.PullbackCone f g),
      Nonempty (Limits.IsLimit c) ∧
      Algebra.FiniteType A R₁ ∧ Algebra.FiniteType A R₂ ∧ Algebra.FiniteType A R₃ ∧
      ¬ Algebra.FiniteType A c.pt) ∧
    (∀ (A : Type) [CommRing A] [IsNoetherianRing A]
      {J : Type} [SmallCategory J] [Finite J] (F : J ⥤ CommAlgCat.{0} A)
      (c : Limits.Cone F), Limits.IsLimit c →
      (∀ j, Module.Finite A (F.obj j)) → Module.Finite A c.pt) ∧
    (∃ (A : Type) (_ : CommRing A)
      (R₁ R₂ R₃ : CommAlgCat.{0} A) (f : R₁ ⟶ R₃) (g : R₂ ⟶ R₃)
      (c : Limits.PullbackCone f g),
      Nonempty (Limits.IsLimit c) ∧
      Module.Finite A R₁ ∧ Module.Finite A R₂ ∧ Module.Finite A R₃ ∧
      ¬ Module.Finite A c.pt) := by
  sorry

end OMA.S_mo_188329
