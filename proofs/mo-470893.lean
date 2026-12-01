import OMAStatements.S_mo_470893
import Mathlib

open CategoryTheory OMA.S_mo_470893

theorem OMA.solution : type_of% @OMA.S_mo_470893.main := by
  intro G A _ _ _ π
  let toHom :
      { φ : G → A // ∀ a b : G, φ (a * b) = φ a + a • φ b } →
        (Over.mk (𝟙 (GrpCat.of G)) ⟶ Over.mk π) := fun φ =>
    Over.homMk
      (GrpCat.ofHom
        { toFun := fun g => ⟨Multiplicative.ofAdd (φ.1 g), g⟩
          map_one' := by
            have h1 : φ.1 1 = 0 := by
              have h := φ.2 1 1
              simp only [mul_one, one_smul] at h
              exact left_eq_add.mp h
            ext <;> simp [h1]
          map_mul' := fun a b => by
            rw [SemidirectProduct.mul_def]
            refine SemidirectProduct.ext ?_ rfl
            simp [φ.2 a b, mulActionOfDistribMulAction, AddEquiv.toMultiplicative,
              DistribMulAction.toAddEquiv] })
      (by
        ext g
        rfl)
  let invHom :
      (Over.mk (𝟙 (GrpCat.of G)) ⟶ Over.mk π) →
        { φ : G → A // ∀ a b : G, φ (a * b) = φ a + a • φ b } := fun f =>
    ⟨fun g => Multiplicative.toAdd (f.left g).left, fun a b => by
      have hw : ∀ g : G, (f.left g).right = g := fun g => by
        have h := congrArg (fun k => k g) f.w
        exact h
      have hmul : f.left (a * b) = f.left a * f.left b := map_mul f.left.hom a b
      have hleft := congrArg SemidirectProduct.left hmul
      rw [SemidirectProduct.mul_left, hw a] at hleft
      have hadd := congrArg Multiplicative.toAdd hleft
      simpa [mulActionOfDistribMulAction, AddEquiv.toMultiplicative,
        DistribMulAction.toAddEquiv] using hadd⟩
  refine ⟨⟨toHom, invHom, ?_, ?_⟩, fun φ g => rfl⟩
  · intro φ
    ext g
    rfl
  · intro f
    apply Over.OverMorphism.ext
    ext g
    refine SemidirectProduct.ext rfl ?_
    have h := congrArg (fun k => k g) f.w
    exact h.symm
