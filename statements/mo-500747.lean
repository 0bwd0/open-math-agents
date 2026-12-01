import Mathlib

/-!
# Lifting to a morphism between schemes
[Source](https://mathoverflow.net/questions/500747)
-/

namespace OMA.S_mo_500747

open AlgebraicGeometry CategoryTheory

/-- An `L`-valued point of a `k`-scheme `X`. -/
def PointOver {k : Type} [Field k] {X : Scheme.{0}} (pX : X ⟶ Spec (.of k))
    (L : Type) [Field L] [Algebra k L] : Type :=
  { x : Spec (.of L) ⟶ X // x ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap k L)) }

/-- Base change of an `L₁`-point along a `k`-algebra homomorphism `L₁ →ₐ[k] L₂`. -/
noncomputable def mapPoint {k : Type} [Field k] {X : Scheme.{0}} {pX : X ⟶ Spec (.of k)}
    {L₁ L₂ : Type} [Field L₁] [Field L₂] [Algebra k L₁] [Algebra k L₂]
    (φ : L₁ →ₐ[k] L₂) (x : PointOver pX L₁) : PointOver pX L₂ :=
  ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x.1, by
    rw [Category.assoc, x.2, ← Spec.map_comp]
    congr 1
    ext a
    exact φ.commutes a⟩

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k]
    (X Y : Scheme.{0}) (pX : X ⟶ Spec (.of k)) (pY : Y ⟶ Spec (.of k))
    [IsIntegral X] [IsIntegral Y] [Smooth pX] [Smooth pY]
    [IsSeparated pX] [IsSeparated pY] [QuasiCompact pX] [QuasiCompact pY]
    (η : ∀ (L : Type) [Field L] [Algebra k L], PointOver pX L → PointOver pY L),
    (∀ (L : Type) [Field L] [Algebra k L], Function.Bijective (η L)) →
    (∀ (L₁ L₂ : Type) [Field L₁] [Field L₂] [Algebra k L₁] [Algebra k L₂]
      (φ : L₁ →ₐ[k] L₂) (x : PointOver pX L₁),
      η L₂ (mapPoint φ x) = mapPoint φ (η L₁ x)) →
    ∃ (f : X ⟶ Y), f ≫ pY = pX ∧
      ∀ (L : Type) [Field L] [Algebra k L] (x : PointOver pX L),
        (η L x).1 = x.1 ≫ f := by
  sorry

end OMA.S_mo_500747
