import Mathlib

/-!
# when upper triangular matrix modulo prime ideals implies upper triangular?
[Source](https://mathoverflow.net/questions/132400)
-/

namespace OMA.S_mo_132400

theorem main :
    ∀ (A : Type*) [CommRing A] [IsLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
      (n : ℕ) (M : Matrix.GeneralLinearGroup (Fin n) A)
      (μ : Fin n → IsLocalRing.ResidueField A),
      Function.Injective μ →
      (M.1.map (IsLocalRing.residue A)).charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (μ i)) →
      ∃ P : Matrix.GeneralLinearGroup (Fin n) A,
        (P * M * P⁻¹).1.IsUpperTriangular := by
  sorry

end OMA.S_mo_132400
