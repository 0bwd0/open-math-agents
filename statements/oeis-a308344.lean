import Mathlib

/-! # A308344: pentagonal numbers indexed by twin ranks
https://oeis.org/A308344

The two descriptions agree, and unboundedness of these pentagonal numbers
is equivalent to the twin prime conjecture.
-/
namespace OMA.S_oeis_a308344

def TwinRank (k : ℕ) : Prop := Nat.Prime (6*k-1) ∧ Nat.Prime (6*k+1)

def pentagonal (k : ℕ) : ℕ := k*(3*k-1)/2

def Term (a : ℕ) : Prop := ∃ k : ℕ, 0 < k ∧ TwinRank k ∧ a = pentagonal k

theorem main : (∀ a : ℕ,
    (∃ p : ℕ, 3 < p ∧ Nat.Prime p ∧ Nat.Prime (p+2) ∧ a = (p^2-1)/24) ↔ Term a) ∧
    ((∀ N : ℕ, ∃ a > N, Term a) ↔
     (∀ N : ℕ, ∃ p > N, Nat.Prime p ∧ Nat.Prime (p+2))) := by sorry
end OMA.S_oeis_a308344
