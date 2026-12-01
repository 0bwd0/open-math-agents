import Mathlib

/-!
# Behaviour of an étale morphism under Galois action on points
[Source](https://mathoverflow.net/questions/242399)
-/

namespace OMA.S_mo_242399

open AlgebraicGeometry CategoryTheory

theorem main :
    ∀ (k : Type) [Field k] [CharZero k]
      (X Y : Scheme.{0})
      (pX : X ⟶ Spec (CommRingCat.of k))
      (pY : Y ⟶ Spec (CommRingCat.of k))
      (f : X ⟶ Y) [Etale f] (_hf : f ≫ pY = pX)
      (K L Kbar : Type) [Field K] [Field L] [Field Kbar]
      [Algebra k K] [Algebra k L] [Algebra k Kbar]
      [Algebra K L] [Algebra K Kbar] [Algebra L Kbar]
      [IsScalarTower k K L] [IsScalarTower k K Kbar] [IsScalarTower K L Kbar]
      [FiniteDimensional K L] [IsGalois K L] [IsAlgClosure K Kbar]
      (x : Spec (CommRingCat.of L) ⟶ X)
      (_hx : x ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap k L)))
      (y : Spec (CommRingCat.of K) ⟶ Y)
      (_hy : y ≫ pY = Spec.map (CommRingCat.ofHom (algebraMap k K)))
      (_hxy : x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ y)
      (σ : Kbar ≃ₐ[K] Kbar),
      (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap L Kbar)) ≫ x)) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap K Kbar)) ≫ y := by
  sorry

end OMA.S_mo_242399
