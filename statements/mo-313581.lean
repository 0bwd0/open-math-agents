import Mathlib

/-!
# Defineing a Sheaf of rings over a topological space
[Source](https://mathoverflow.net/questions/313581)

Given a topological space `X`, a commutative ring `R`, and a family of multiplicatively closed
subsets `S x` of `R` such that the vanishing locus of `a / 1` in `Localization (S x)` contains
a clopen neighborhood of every point in it, there exists a sheaf of commutative rings `F` on `X`
equipped with a global ring homomorphism `φ : R → F(X)` and injective stalk-to-localization maps
`ψ x : F_x → S_x⁻¹ R` compatible with `R → S_x⁻¹ R` whose image is `im(R → S_x⁻¹ R)`.
-/

namespace OMA.S_mo_313581

open CategoryTheory TopCat Opposite

universe u

theorem main : ∀ (X R : Type u) [TopologicalSpace X] [CommRing R]
    (S : X → Submonoid R),
    (∀ (a : R) (x : X), algebraMap R (Localization (S x)) a = 0 →
      ∃ U : Set X, IsClopen U ∧ x ∈ U ∧
        ∀ y ∈ U, algebraMap R (Localization (S y)) a = 0) →
    ∃ (F : TopCat.Sheaf CommRingCat.{u} (TopCat.of X))
      (φ : CommRingCat.of R ⟶ F.presheaf.obj (op ⊤))
      (ψ : ∀ x : X, F.presheaf.stalk x ⟶ CommRingCat.of (Localization (S x))),
      ∀ x : X,
        Function.Injective (ψ x) ∧
        φ ≫ F.presheaf.germ ⊤ x trivial ≫ ψ x =
          CommRingCat.ofHom (algebraMap R (Localization (S x))) ∧
        Set.range (ψ x) = Set.range (algebraMap R (Localization (S x))) := by
  sorry

end OMA.S_mo_313581
