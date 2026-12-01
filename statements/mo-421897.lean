import Mathlib
/-! # A minimal size of a set of tuples for an upper bound of a distance between any pair of elements
https://mathoverflow.net/questions/421897

An exact recurrence on residual pair sets. Permutations map labels to positions, i.e. represent the inverse of the displayed tuple.
-/
namespace OMA.S_mo_421897
abbrev P (n : ℕ) := Equiv.Perm (Fin n)
abbrev E (n : ℕ) := Fin n × Fin n
def near {n : ℕ} (k : ℕ) (p : P n) (e : E n) : Bool := decide (Nat.dist (p e.1).val (p e.2).val - 1 ≤ k)
def pairs (n : ℕ) : Finset (E n) := Finset.univ.filter (fun e => e.1 ≠ e.2)
def cost {n : ℕ} (k : ℕ) : List (P n) → Finset (E n) → ℕ
| [], r => if r = ∅ then 0 else n.factorial + 1
| p :: ps, r => min (cost k ps r) (1 + cost k ps (r.filter fun e => !(near k p e)))
def covers {n : ℕ} (k : ℕ) (s : Finset (P n)) (r : Finset (E n)) := ∀ e ∈ r, ∃ p ∈ s, near k p e = true
theorem main : ∀ (n k : ℕ), 2 < n → k ≤ n - 3 → ∀ (ps : List (P n)), ps.toFinset = Finset.univ → IsLeast ((fun s : Finset (P n) => s.card) '' {s | covers k s (pairs n)}) (cost k ps (pairs n)) := by sorry
end OMA.S_mo_421897
