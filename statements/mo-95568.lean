import Mathlib

/-!
# Subset sums as a matrix-vector product

For the collection of subset sums in the question, form the 0–1 incidence
matrix whose (i,j) entry records whether j belongs to the ith subset. Its
product with the vector of integer entries computes all the requested sums.
The theorem verifies this exact representation for finite indexed subsets.

Source: https://mathoverflow.net/questions/95568
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_95568

theorem main : ∀ n : ℕ, ∀ (x : Fin n → ℤ) (S : Fin n → Finset (Fin n)),
    Matrix.mulVec (fun i j => if j ∈ S i then 1 else 0) x =
      (fun i => ∑ j ∈ S i, x j) := by sorry

end OMA.S_mo_95568