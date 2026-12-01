import Mathlib
/-! # Spectrum of an almost Hamiltonian matrix
https://mathoverflow.net/questions/463808

A sufficient block criterion: the correction of the lower left block is in the image
of the Sylvester operator restricted to the two-sided annihilator of B.
-/
namespace OMA.S_mo_463808
open Matrix
noncomputable def herm {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) :=
  (2 : ℂ)⁻¹ • (C + C.conjTranspose)

theorem main : ∀ (n : ℕ), 0 < n → ∀ (A B C : Matrix (Fin n) (Fin n) ℂ),
    A.IsDiag → B.IsHermitian → C.rank = 1 → ¬ C.IsHermitian →
    (∃ X : Matrix (Fin n) (Fin n) ℂ, B * X = 0 ∧ X * B = 0 ∧
      X * A + A.conjTranspose * X = herm C - C) →
    (fromBlocks A B C (-A.conjTranspose)).charpoly =
    (fromBlocks A B (herm C) (-A.conjTranspose)).charpoly := by sorry
end OMA.S_mo_463808
