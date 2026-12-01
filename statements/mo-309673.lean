import Mathlib

/-!
# Inclusion of local rings in integral, separated schemes
[Source](https://mathoverflow.net/questions/309673)
-/

namespace OMA.S_mo_309673

open AlgebraicGeometry

theorem main :
    ∀ (X : Scheme.{0}) [IsNoetherian X] [IsIntegral X] [X.IsSeparated],
      (∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z)) →
      ∀ x y : X, y ∉ closure ({x} : Set X) →
      ¬ ((algebraMap (X.presheaf.stalk y) X.functionField).range ≤
          (algebraMap (X.presheaf.stalk x) X.functionField).range) := by
  sorry

end OMA.S_mo_309673
