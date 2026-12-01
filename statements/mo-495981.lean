import Mathlib

/-!
# Lie algebras with "trivial" Killing form
[Source](https://mathoverflow.net/questions/495981)
-/

namespace OMA.S_mo_495981

theorem main :
    ∀ (K : Type) [Field K] (p : ℕ) [CharP K p],
      p ≠ 0 → p ≠ 2 → p ≠ 3 →
      ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra K L),
        Module.Finite K L ∧ killingForm K L = 0 ∧ ¬ LieAlgebra.IsSolvable L := by
  sorry

end OMA.S_mo_495981
