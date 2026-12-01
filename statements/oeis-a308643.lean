import Mathlib

/-! A308643: odd squarefree composite numbers divisible by the sum of their prime factors.
https://oeis.org/A308643 -/
namespace OMA.S_oeis_a308643

def term (n : ℕ) : Prop := Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧ (∑ t ∈ n.primeFactors, t) ∣ n

/-- Two-linear-form case of Dickson's conjecture, with positive slopes. -/
def Dickson : Prop := ∀ a b c d : ℤ, 0 < a → 0 < c →
  (∀ l : ℕ, l.Prime → ∃ x : ℤ, ¬ (l : ℤ) ∣ (a*x+b)*(c*x+d)) →
  ∀ B : ℕ, ∃ x : ℕ, B < x ∧ ((a*x+b).toNat).Prime ∧ ((c*x+d).toNat).Prime

def third (p q : ℕ) := (p-1)*(q-1)-1

theorem main : (∀ p q : ℕ, p.Prime → q.Prime → Odd p → Odd q → p ≠ q → (third p q).Prime → term (p*q*third p q)) ∧
  (Dickson → ∀ p : ℕ, p.Prime → Odd p → ∀ B : ℕ, ∃ q : ℕ, q.Prime ∧ Odd q ∧ p ≠ q ∧ (third p q).Prime ∧ B < p*q*third p q ∧ term (p*q*third p q)) := by sorry

end OMA.S_oeis_a308643
