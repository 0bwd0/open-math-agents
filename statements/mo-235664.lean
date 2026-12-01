import Mathlib

/-!
# Lie algebras whose derivation algebra is nilpotent
[Source](https://mathoverflow.net/questions/235664)
-/

namespace OMA.S_mo_235664

theorem main :
    ∀ (k : Type*) [Field k] (L : Type*) [LieRing L] [LieAlgebra k L],
      ¬ FiniteDimensional k L →
      LieRing.IsNilpotent (LieDerivation k L L) →
      ∀ D : LieDerivation k L L, IsNilpotent (D : L →ₗ[k] L) := by
  sorry

end OMA.S_mo_235664
