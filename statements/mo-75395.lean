import Mathlib

/-! # Upper bound on the number of shortest vectors in a lattice
Source: https://mathoverflow.net/questions/75395

With respect to an integer basis, a lattice of rank `r` in Euclidean `d`-space
is parametrized by an injective additive map from `ℤ^r`. Count the nonzero
coefficient vectors whose images have least norm among all nonzero vectors.
-/
namespace OMA.S_mo_75395

def Shortest {r d : ℕ} (φ : (Fin r → ℤ) →+ EuclideanSpace ℝ (Fin d)) :=
  {z : Fin r → ℤ // z ≠ 0 ∧ ∀ w : Fin r → ℤ, w ≠ 0 → ‖φ z‖ ≤ ‖φ w‖}

theorem main : ∀ (r d : ℕ) (_ : 0 < r) (_ : 0 < d)
    (φ : (Fin r → ℤ) →+ EuclideanSpace ℝ (Fin d)), Function.Injective φ →
    Finite (Shortest φ) ∧ Nat.card (Shortest φ) ≤ 3 ^ r := by sorry

end OMA.S_mo_75395
