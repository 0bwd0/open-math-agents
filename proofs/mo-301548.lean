import OMAStatements.S_mo_301548
import Mathlib

open OMA.S_mo_301548
open scoped Quaternion

private def mkBasis {k : Type*} [Field k] [CharP k 2]
    (a₁ b₁ a₂ b₂ u v : k) (ha : a₁ + (u ^ 2 + u) = a₂) (hb : v ^ 2 * b₁ = b₂) :
    QuaternionAlgebra.Basis ℍ[k, a₁, 1, b₁] a₂ 1 b₂ where
  i := genX a₁ b₁ + algebraMap k ℍ[k, a₁, 1, b₁] u
  j := v • genY a₁ b₁
  k := (genX a₁ b₁ + algebraMap k ℍ[k, a₁, 1, b₁] u) * (v • genY a₁ b₁)
  i_mul_i := by
    subst ha; subst hb
    ext <;> simp [genX, Algebra.algebraMap_eq_smul_one]
    · have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
      linear_combination -(u * h2)
    · have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
      linear_combination u * h2
  j_mul_j := by
    subst hb
    ext <;> simp [genY]
    ring
  i_mul_j := rfl
  j_mul_i := by
    ext <;> simp [genX, genY, Algebra.algebraMap_eq_smul_one]
    have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
    linear_combination u * v * h2

private lemma liftHom_genX {k : Type*} [Field k] [CharP k 2]
    (a₁ b₁ a₂ b₂ u v : k) (ha : a₁ + (u ^ 2 + u) = a₂) (hb : v ^ 2 * b₁ = b₂) :
    (mkBasis a₁ b₁ a₂ b₂ u v ha hb).liftHom (genX a₂ b₂) =
      genX a₁ b₁ + algebraMap k ℍ[k, a₁, 1, b₁] u := by
  change (mkBasis a₁ b₁ a₂ b₂ u v ha hb).lift ⟨0, 1, 0, 0⟩ = _
  simp [QuaternionAlgebra.Basis.lift, mkBasis]

private lemma liftHom_genY {k : Type*} [Field k] [CharP k 2]
    (a₁ b₁ a₂ b₂ u v : k) (ha : a₁ + (u ^ 2 + u) = a₂) (hb : v ^ 2 * b₁ = b₂) :
    (mkBasis a₁ b₁ a₂ b₂ u v ha hb).liftHom (genY a₂ b₂) =
      v • genY a₁ b₁ := by
  change (mkBasis a₁ b₁ a₂ b₂ u v ha hb).lift ⟨0, 0, 1, 0⟩ = _
  simp [QuaternionAlgebra.Basis.lift, mkBasis]

theorem OMA.solution : type_of% @OMA.S_mo_301548.main := by
  intro k _ _ a b
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · ext <;> simp [genX, sq, Algebra.algebraMap_eq_smul_one]
    exact CharTwo.add_self_eq_zero (1 : k)
  · ext <;> simp [genY, sq, Algebra.algebraMap_eq_smul_one]
  · ext <;> simp [genX, genY]
    · exact (CharTwo.add_self_eq_zero (1 : k)).symm
    · exact (CharTwo.neg_eq (1 : k)).symm
  · intro u v hv
    let a' := a + (u ^ 2 + u)
    let b' := v ^ 2 * b
    have ha : a' + (u ^ 2 + u) = a := by
      dsimp [a']
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have hb : (v⁻¹) ^ 2 * b' = b := by
      dsimp [b']
      field_simp [hv]
    let f : ℍ[k, a', 1, b'] →ₐ[k] ℍ[k, a, 1, b] :=
      (mkBasis a b a' b' u v rfl rfl).liftHom
    let g : ℍ[k, a, 1, b] →ₐ[k] ℍ[k, a', 1, b'] :=
      (mkBasis a' b' a b u v⁻¹ ha hb).liftHom
    have hfg : f.comp g = AlgHom.id k ℍ[k, a, 1, b] := by
      apply QuaternionAlgebra.hom_ext
      · change f (g (genX a b)) = genX a b
        rw [liftHom_genX, map_add, AlgHom.commutes, liftHom_genX]
        ext <;> simp [genX, Algebra.algebraMap_eq_smul_one]
        exact CharTwo.add_self_eq_zero u
      · change f (g (genY a b)) = genY a b
        rw [liftHom_genY, map_smul, liftHom_genY, smul_smul, inv_mul_cancel₀ hv, one_smul]
    have hgf : g.comp f = AlgHom.id k ℍ[k, a', 1, b'] := by
      apply QuaternionAlgebra.hom_ext
      · change g (f (genX a' b')) = genX a' b'
        rw [liftHom_genX, map_add, AlgHom.commutes, liftHom_genX]
        ext <;> simp [genX, Algebra.algebraMap_eq_smul_one]
        exact CharTwo.add_self_eq_zero u
      · change g (f (genY a' b')) = genY a' b'
        rw [liftHom_genY, map_smul, liftHom_genY, smul_smul, mul_inv_cancel₀ hv, one_smul]
    refine ⟨AlgEquiv.ofAlgHom f g hfg hgf, ?_, ?_⟩
    · exact liftHom_genX a b a' b' u v rfl rfl
    · exact liftHom_genY a b a' b' u v rfl rfl
