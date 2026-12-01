import Mathlib
/-! # Quantifying the sense in which the Thue-Morse sequence is the fairest turn taking algorithm
https://mathoverflow.net/questions/394169 -/
namespace OMA.S_mo_394169

def digit (n : ℕ) : Bool := decide (n ∈ ([0,3,5,6,9,10,12,15] : List ℕ))

/-- Group four append-complement steps into a single base-sixteen step. -/
def tm (n : ℕ) : Bool := if h : n < 16 then digit n else
  if tm (n / 16) then digit (n % 16) else !(digit (n % 16))
termination_by n

def V (a : ℕ → Bool) : ℕ → ℕ → ℤ
  | 0, i => if a i then 1 else -1
  | k+1, n => ∑ i ∈ Finset.range n, V a k i

def cost (a : ℕ → Bool) (k n : ℕ) : ℤ := ∑ i ∈ Finset.range (n+1), |V a k i|

def dominates (a b : ℕ → Bool) : Prop := ∀ k > 0, ∃ N > 0, ∀ n > N, cost b k n ≤ cost a k n

theorem main : ∀ a : ℕ → Bool, a 0 = true → a ≠ tm → dominates a tm ∧ ¬ dominates tm a := by sorry
end OMA.S_mo_394169
