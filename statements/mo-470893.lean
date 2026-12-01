import Mathlib

/-!
# Crossed homomorphism as morphism in the ambient category
[Source](https://mathoverflow.net/questions/470893)
-/

namespace OMA.S_mo_470893

open CategoryTheory

universe u

def mulActionOfDistribMulAction {G A : Type u} [Group G] [AddGroup A] [DistribMulAction G A] :
    G →* MulAut (Multiplicative A) where
  toFun g := AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv A g)
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    simp [mul_smul]

theorem main :
    ∀ (G A : Type u) [Group G] [AddGroup A] [DistribMulAction G A],
      let π : GrpCat.of (Multiplicative A ⋊[mulActionOfDistribMulAction] G) ⟶ GrpCat.of G :=
        GrpCat.ofHom SemidirectProduct.rightHom
      ∃ e :
        { φ : G → A // ∀ a b : G, φ (a * b) = φ a + a • φ b } ≃
          (Over.mk (𝟙 (GrpCat.of G)) ⟶ Over.mk π),
        ∀ φ g, (e φ).left g = ⟨Multiplicative.ofAdd (φ.1 g), g⟩ := by
  sorry

end OMA.S_mo_470893
