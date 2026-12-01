import Mathlib

/-! # Counting SUBSET SUM in pseudo-polynomial time
https://mathoverflow.net/questions/94992 -/
namespace OMA.S_mo_94992

def row (r : ℕ) (f : ℤ → ℕ) : Array ℕ :=
  Array.ofFn (fun i : Fin (2*r+1) => f ((i.val : ℤ) - r))

def readRow (r : ℕ) (v : Array ℕ) (t : ℤ) : ℕ :=
  if 0 ≤ t + r then v[(t + r).toNat]?.getD 0 else 0

def dp (a : ℕ → ℤ) (r : ℕ) : ℕ → Array ℕ × ℕ
  | 0 => let v := row r (fun t => if t = 0 then 1 else 0); (v, v.size)
  | k+1 => let (old, cost) := dp a r k
           let v := row r (fun t => readRow r old t + readRow r old (t - a k))
           (v, cost + v.size)

def ways (a : ℕ → ℤ) (n : ℕ) (t : ℤ) : ℕ :=
  (((Finset.range n).powerset).filter (fun s => (∑ i ∈ s, a i) = t)).card

theorem main : ∀ (a : ℕ → ℤ) (n M : ℕ), (∀ i < n, |a i| ≤ (M : ℤ)) →
    (∀ t, readRow (n*M) (dp a (n*M) n).1 t = ways a n t) ∧
    (dp a (n*M) n).2 = (n+1)*(2*(n*M)+1) := by sorry
end OMA.S_mo_94992
