import Mathlib

/-! # A316589: Primes whose next prime with prime Collatz stopping time takes the same number of steps

Source: https://oeis.org/A316589
-/
namespace OMA.S_oeis_a316589

def step (n : ℕ) := if n % 2 = 0 then n / 2 else 3*n+1

def Hits (n k : ℕ) : Prop := step^[k] n = 1 ∧ ∀ j < k, step^[j] n ≠ 1

def Qualifies (n : ℕ) : Prop := n.Prime ∧ ∃ k, k.Prime ∧ Hits n k

noncomputable def nextCandidate (p : ℕ) := sInf {n : ℕ | p < n ∧ Qualifies n}

def InSequence (p : ℕ) : Prop := p.Prime ∧ p < nextCandidate p ∧ ∃ k, k.Prime ∧ Hits p k ∧ Hits (nextCandidate p) k

theorem main : (∀ p : ℕ, InSequence p ↔ ∃ q k : ℕ, p < q ∧ p.Prime ∧ q.Prime ∧ k.Prime ∧ Hits p k ∧ Hits q k ∧ ∀ n, p < n → n < q → ¬ Qualifies n) ∧
    InSequence 149 ∧ nextCandidate 149 = 163 ∧ Nat.Prime 23 ∧ Hits 149 23 ∧ Hits 163 23 ∧
    (∀ n, 149 < n → n < 163 → n.Prime → n = 151 ∨ n = 157) ∧
    Nat.Prime 151 ∧ Hits 151 15 ∧ Nat.Prime 157 ∧ Hits 157 36 := by sorry

end OMA.S_oeis_a316589
