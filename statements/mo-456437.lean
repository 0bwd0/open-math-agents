import Mathlib

/-!
Source: https://mathoverflow.net/questions/456437

Can every compact T₁ space be assigned a continuous surjection from a compact
Hausdorff space with controlled cardinality, so that each continuous map
between the original spaces admits a lift between their assigned covers?
Compact here means that every open cover has a finite subcover and does not
incorporate any separation assumption.

A cover records its source, its continuous surjection and the explicit
triple-exponential cardinal bound proposed in the question. The lift need
only exist separately for each map. The equality of continuous maps says
that the square commutes. All spaces are taken in one universe.
The MathOverflow question has no posted answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_456437

abbrev Input := {X : TopCat.{0} // CompactSpace X ∧ T1Space X}

structure Cover (X : TopCat.{0}) where
  source : CompHaus.{0}
  projection : C(source, X)
  onto : Function.Surjective projection
  sizeBound : Cardinal.mk source < (2 : Cardinal) ^ ((2 : Cardinal) ^ ((2 : Cardinal) ^ Cardinal.mk X))

theorem main : ∃ R : (X : Input) → Cover X.val,
    ∀ (S X : Input) (f : C(S.val, X.val)), ∃ g : C((R S).source, (R X).source),
      (R X).projection.comp g = f.comp (R S).projection := by
  sorry

end OMA.S_mo_456437

