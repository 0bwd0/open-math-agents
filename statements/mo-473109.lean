import Mathlib

/-! # Existence of hypersurfaces in projective space not containing any lines
https://mathoverflow.net/questions/473109 -/

namespace OMA.S_mo_473109

open MvPolynomial

/-- Over a finite field one can even avoid every rational point. A projective
line over the field is the projectivization of a two-dimensional subspace. -/
theorem main : ∀ (k : Type*) [Field k] [Fintype k] (n : ℕ), 1 ≤ n →
    ∃ (d : ℕ) (F : MvPolynomial (Fin (n+1)) k), 0 < d ∧ F ≠ 0 ∧
      F.IsHomogeneous d ∧ (∀ x : Fin (n+1) → k, x ≠ 0 → eval x F ≠ 0) ∧
      ∀ L : Submodule k (Fin (n+1) → k), Module.finrank k L = 2 →
        ∃ x ∈ L, eval x F ≠ 0 := by sorry

end OMA.S_mo_473109
