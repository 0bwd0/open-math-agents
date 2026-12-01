import Mathlib

/-!
# Maximal ideals in polynomial rings over algebraically closed fields - when Weak Nullstellensatz does not apply
[Source](https://mathoverflow.net/questions/53952)
-/

namespace OMA.S_mo_53952

theorem main :
    ∀ (k S : Type) [Field k] [IsAlgClosed k],
      ((∀ m : Ideal (MvPolynomial S k), m.IsMaximal →
          Function.Bijective (algebraMap k (MvPolynomial S k ⧸ m))) ↔
        Cardinal.mk S < Cardinal.mk k) ∧
      (Cardinal.mk k ≤ Cardinal.mk S →
        ∀ (L : Type) [Field L] [Algebra k L],
          (∃ m : Ideal (MvPolynomial S k), m.IsMaximal ∧
            Nonempty ((MvPolynomial S k ⧸ m) ≃ₐ[k] L)) ↔
          Cardinal.mk L ≤ Cardinal.mk S) ∧
      (∀ (L₁ L₂ : Type) [Field L₁] [Field L₂] [Algebra k L₁] [Algebra k L₂]
          (φ₁ : MvPolynomial S k →ₐ[k] L₁) (φ₂ : MvPolynomial S k →ₐ[k] L₂),
          Function.Surjective φ₁ → Function.Surjective φ₂ →
          (RingHom.ker φ₁.toRingHom = RingHom.ker φ₂.toRingHom ↔
            ∃ e : L₁ ≃ₐ[k] L₂, e.toAlgHom.comp φ₁ = φ₂)) := by
  sorry

end OMA.S_mo_53952
