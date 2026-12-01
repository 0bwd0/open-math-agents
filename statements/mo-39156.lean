import Mathlib

namespace OMA.S_mo_39156

/-- https://mathoverflow.net/questions/39156
The standard packing upper bound holds uniformly even when k and ℓ vary
with n: a family of k-subsets with pairwise intersections smaller than ℓ
has size times binom(k,ℓ) at most binom(n,ℓ). This is an exact finite
bound, not an asymptotic lower bound. -/
theorem main (n k l : ℕ) (F : Finset (Finset (Fin n)))
    (hk : ∀ A ∈ F, A.card = k)
    (hi : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card < l) :
    F.card * Nat.choose k l ≤ Nat.choose n l := by
  sorry

end OMA.S_mo_39156