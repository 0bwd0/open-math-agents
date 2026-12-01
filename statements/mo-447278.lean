import Mathlib
/-! # A combinatorial triangle for the Bernoulli numbers
https://mathoverflow.net/questions/447278
-/
namespace OMA.S_mo_447278
open Finset

def width (n : ℕ) (j : Fin (n+1)) := n.choose j.val
def period (n : ℕ) := univ.lcm (width n)

/-- A bank of synchronously advancing wheels, initially all at zero. -/
def wheels (n t : ℕ) (j : Fin (n+1)) := t % width n j

def Aligned (n : ℕ) (k : Fin (n+1)) :=
  {s : Fin (n+1) → ℕ // (∃ t : ℕ, s = wheels n t) ∧ s k = 0}

def descents {n : ℕ} (p : Equiv.Perm (Fin n)) :=
  (univ.filter fun i : Fin n => ∃ h : i.val + 1 < n, p ⟨i.val+1,h⟩ < p i).card

/-- First-order Eulerian numbers in their standard permutation definition. -/
noncomputable def eulerian (n k : ℕ) := Nat.card {p : Equiv.Perm (Fin n) // descents p = k}

/-- The objects are descent-restricted permutations carrying a reachable wheel configuration aligned at k. -/
theorem main : ∀ (n : ℕ) (k : Fin (n+1)),
  Nat.card (Aligned n k × {p : Equiv.Perm (Fin n) // descents p = k.val}) =
    period n / width n k * eulerian n k.val := by sorry
end OMA.S_mo_447278
