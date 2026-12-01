import Mathlib

/-!
# Binary unions are effective in abelian categories
[Source](https://mathoverflow.net/questions/415040)

In an abelian category `C`, for any two subobjects `S, T : Subobject M` of an object `M`:
1. The natural commutative square formed by `S ⊓ T`, `S`, `T`, and `S ⊔ T` is both cartesian
   (`IsPullback`) and cocartesian (`IsPushout`), i.e., binary unions are effective.
2. For any pushout `Q` of `S ← S ⊓ T → T`, the canonical induced morphism `k : Q ⟶ (S ⊔ T : C)`
   is a monomorphism (and in fact an isomorphism).
-/

namespace OMA.S_mo_415040

open CategoryTheory CategoryTheory.Limits

universe u v

theorem main : ∀ {C : Type u} [Category.{v} C] [Abelian C] {M : C} (S T : Subobject M),
    IsPullback (Subobject.ofLE (S ⊓ T) S inf_le_left)
      (Subobject.ofLE (S ⊓ T) T inf_le_right)
      (Subobject.ofLE S (S ⊔ T) le_sup_left)
      (Subobject.ofLE T (S ⊔ T) le_sup_right) ∧
    IsPushout (Subobject.ofLE (S ⊓ T) S inf_le_left)
      (Subobject.ofLE (S ⊓ T) T inf_le_right)
      (Subobject.ofLE S (S ⊔ T) le_sup_left)
      (Subobject.ofLE T (S ⊔ T) le_sup_right) ∧
    (∀ {Q : C} {iS : (S : C) ⟶ Q} {iT : (T : C) ⟶ Q}
      (_ : IsPushout (Subobject.ofLE (S ⊓ T) S inf_le_left)
        (Subobject.ofLE (S ⊓ T) T inf_le_right) iS iT)
      (k : Q ⟶ ((S ⊔ T : Subobject M) : C)),
      iS ≫ k = Subobject.ofLE S (S ⊔ T) le_sup_left →
      iT ≫ k = Subobject.ofLE T (S ⊔ T) le_sup_right →
      Mono k ∧ IsIso k) := by
  sorry

end OMA.S_mo_415040
