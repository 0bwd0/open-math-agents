import Mathlib

/-!
# Periodic star-subsemigroups of complex matrices are inverse star-semigroups

Source: https://mathoverflow.net/questions/431022
Credit: @thechendev-tech

Every periodic sub-star-semigroup S of M_n(C) (a subset closed under matrix multiplication
and conjugate transposition such that for every A in S there exists m >= 1 with A^(2*m) = A^m)
is an inverse star-semigroup: for all A, B in S,
  A * Aᴴ * A = A  and  A * Aᴴ * B * Bᴴ = B * Bᴴ * A * Aᴴ.
-/

namespace OMA.S_mo_431022

theorem main :
    ∀ (n : ℕ) (S : Set (Matrix (Fin n) (Fin n) ℂ)),
      (∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) →
      (∀ A ∈ S, A.conjTranspose ∈ S) →
      (∀ A ∈ S, ∃ m : ℕ, 1 ≤ m ∧ A ^ (2 * m) = A ^ m) →
      (∀ A ∈ S, A * A.conjTranspose * A = A) ∧
      (∀ A ∈ S, ∀ B ∈ S,
        A * A.conjTranspose * (B * B.conjTranspose) =
        B * B.conjTranspose * (A * A.conjTranspose)) := by
  sorry

end OMA.S_mo_431022
