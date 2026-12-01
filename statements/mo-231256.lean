import Mathlib

/-!
# In a Noetherian domain, what can one say if all non-zero non-units are in all but finitely many maximal right ideals?
[Source](https://mathoverflow.net/questions/231256)

In an arbitrary (not necessarily commutative) unital ring `R` — and in particular in any
Noetherian domain — every nonzero nonunit lies in all but finitely many maximal right ideals
if and only if `R` has only finitely many maximal right ideals.
-/

namespace OMA.S_mo_231256

theorem main : ∀ (R : Type*) [Ring R],
    (∀ c : R, c ≠ 0 → ¬ IsUnit c →
      {M : Submodule Rᵐᵒᵖ R | IsCoatom M ∧ c ∉ M}.Finite) ↔
    {M : Submodule Rᵐᵒᵖ R | IsCoatom M}.Finite := by
  sorry

end OMA.S_mo_231256
