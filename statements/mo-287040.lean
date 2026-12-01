import Mathlib

/-! # Number of solutions to n² = x² + y² + 2z²
Source: https://mathoverflow.net/questions/287040
-/
namespace OMA.S_mo_287040

def sols (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {t | (n : ℤ)^2 = t.1^2 + t.2.1^2 + 2*t.2.2^2}

/-- Value of the symbol (-2/p) at odd primes. -/
def chi (p : ℕ) : ℤ := if p % 8 = 1 ∨ p % 8 = 3 then 1 else -1

def localTerm (p k : ℕ) : ℤ :=
  ((p : ℤ)^(k+1)-1) / (p-1 : ℤ) - chi p * (((p : ℤ)^k-1) / (p-1 : ℤ))

theorem main : ∀ n : ℕ, 0 < n → ((sols n).ncard : ℤ) =
    (if n.factorization 2 = 0 then 1 else 3) *
    ∏ p ∈ n.primeFactors.erase 2, localTerm p (n.factorization p) := by
  sorry
end OMA.S_mo_287040
