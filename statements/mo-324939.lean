import Mathlib

/-!
# Any f.p. faithful simple module over a primitive group ring?
[Source](https://mathoverflow.net/questions/324939)
-/

namespace OMA.S_mo_324939

theorem main :
    ∀ (k : Type*) [Field k] (M : Type*) [AddCommGroup M]
      [Module (MonoidAlgebra k (FreeGroup (Fin 2))) M]
      [IsSimpleModule (MonoidAlgebra k (FreeGroup (Fin 2))) M]
      [Module.FinitePresentation (MonoidAlgebra k (FreeGroup (Fin 2))) M],
      ¬ FaithfulSMul (MonoidAlgebra k (FreeGroup (Fin 2))) M := by
  sorry

end OMA.S_mo_324939
