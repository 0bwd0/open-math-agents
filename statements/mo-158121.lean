import Mathlib
/-! # Separations between notions of rank for modules over commutative (semi-)rings with no zero divisors
https://mathoverflow.net/questions/158121 -/
namespace OMA.S_mo_158121
open scoped BigOperators
noncomputable section

def factorRank {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℕ) : ℕ :=
  sInf {k | ∃ (P : Matrix (Fin m) (Fin k) ℕ) (Q : Matrix (Fin k) (Fin n) ℕ), M = P * Q}

def independent {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℕ) (s : Finset (Fin m)) : Prop :=
  ∀ i ∈ s, ∀ k : ℕ, k ≠ 0 → ∀ c : Fin m → ℕ, c i = 0 →
    ¬ ∀ j, k * M i j = ∑ t ∈ s, c t * M t j

def rowRank {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℕ) : ℕ :=
  sSup {d | ∃ s : Finset (Fin m), independent M s ∧ s.card = d}

/-- Even over the naturals, row rank is unbounded with both other ranks at most three. -/
theorem main : ∀ n : ℕ, 3 ≤ n → ∃ M : Matrix (Fin n) (Fin 3) ℕ,
    rowRank M = n ∧ factorRank M ≤ 3 ∧ rowRank M.transpose ≤ 3 := by sorry
end
end OMA.S_mo_158121
