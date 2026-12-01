import Mathlib

/-!
# Functorial description of irreducibility of topological space?
[Source](https://mathoverflow.net/questions/278914)
-/

namespace OMA.S_mo_278914

open CategoryTheory CategoryTheory.Limits Opposite

theorem main :
    ∀ (X : TopCat.{0}),
      IrreducibleSpace X ↔
        PreservesColimit (Functor.empty.{0} TopCat.{0}) (coyoneda.obj (op X)) ∧
          ∀ {C A B : TopCat.{0}} (f : C ⟶ A) (g : C ⟶ B),
            Topology.IsClosedEmbedding f →
            Topology.IsClosedEmbedding g →
            PreservesColimit (span f g) (coyoneda.obj (op X)) := by
  sorry

end OMA.S_mo_278914
