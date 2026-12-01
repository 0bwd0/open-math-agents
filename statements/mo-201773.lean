import Mathlib

/-!
# Connected vs Irreducible Subvarieties
[Source](https://mathoverflow.net/questions/201773)
-/

namespace OMA.S_mo_201773

theorem main :
    ∀ (X : AlgebraicGeometry.Scheme) [AlgebraicGeometry.IsLocallyNoetherian X]
      [AlgebraicGeometry.IsReduced X],
      (∀ x : X, IsIrreducible (connectedComponent x)) ↔
        ∀ x : X, IsDomain (X.presheaf.stalk x) := by
  sorry

end OMA.S_mo_201773
