import Mathlib

/-! ## A188766: Numbers selected by their Goldbach decomposition counts
https://oeis.org/A188766
-/
namespace OMA.S_oeis_a188766

/-- Admissible summands, including the exceptional summand one. -/
def allowed (p : ℕ) : Bool := decide (p = 1 ∨ p.Prime)

/-- Compute the unordered representation count using the smaller summand. -/
def countReps (n : ℕ) : ℕ := ((Finset.range (n+1)).filter fun p => allowed p && allowed (2*n-p)).card

/-- All sequence terms up through a supplied bound. -/
def termsThrough (b : ℕ) : Finset ℕ := (Finset.Icc 1 b).filter fun n => countReps n = 1 ∨ (1 < countReps n ∧ ¬ (countReps n).Prime)

theorem main : ∀ b n : ℕ, n ∈ termsThrough b ↔ 1 ≤ n ∧ n ≤ b ∧
  ∃ s : Finset (ℕ × ℕ), (∀ p q, (p,q) ∈ s ↔ p ≤ q ∧ p+q = 2*n ∧ (p=1 ∨ p.Prime) ∧ (q=1 ∨ q.Prime)) ∧
  (s.card = 1 ∨ ∃ a c : ℕ, 1 < a ∧ 1 < c ∧ s.card = a*c) := by sorry
end OMA.S_oeis_a188766
