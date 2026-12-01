import Mathlib

/-! # Indecomposable semi-local Bézout rings
https://mathoverflow.net/questions/298101

For an indecomposable semilocal ring, the criterion is comparability of divisibility
at each maximal ideal, written with denominators cleared.
-/
namespace OMA.S_mo_298101

theorem main : ∀ (R : Type*) [CommRing R] [Nontrivial R] [Finite (MaximalSpectrum R)],
    (∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) →
    (IsBezout R ↔ ∀ (M : MaximalSpectrum R) (x y : R),
      ∃ s : R, s ∉ M.asIdeal ∧ (x ∣ s * y ∨ y ∣ s * x)) := by sorry

end OMA.S_mo_298101
