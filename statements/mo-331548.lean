import Mathlib

/-!
# Finite dimensionality of fibers of etale ring map
[Source](https://mathoverflow.net/questions/331548)
-/

namespace OMA.S_mo_331548

open scoped TensorProduct

theorem main :
    ∀ (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B],
      ∃ N : ℕ, ∀ (P : PrimeSpectrum A),
        Module.rank P.asIdeal.ResidueField (P.asIdeal.ResidueField ⊗[A] B) ≤ N := by
  sorry

end OMA.S_mo_331548
