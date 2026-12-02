import Mathlib

/-! # Echoes of the chord
https://mathoverflow.net/questions/480800
-/
namespace OMA.S_mo_480800
open Polynomial

def combine (u v : List ℕ) : List ℕ := u.flatMap fun a => v.map (a + ·)
def branch (N n : ℕ) (l : List ℕ) : List ℕ := l.flatMap fun a =>
  List.replicate n 0 ++ List.replicate (N-n) (a+1)
noncomputable def samples (N : ℕ) : List ℕ := Nat.strongRecOn N fun k prev =>
  ((List.finRange k).map fun (i : Fin k) => branch k i (prev i i.isLt)).foldr combine [0]

noncomputable def table (N : ℕ) : ℕ[X] := Nat.strongRecOn N fun k prev =>
  ((List.finRange k).map fun (i : Fin k) =>
    C (i.val * (prev i i.isLt).eval 1) + C (k-i.val) * X * prev i i.isLt).prod

theorem main : ∀ N : ℕ, let l := samples N; let p := table N
  ((l.sum : ℚ) / l.length = ((p.derivative.eval 1 : ℕ) : ℚ) / (p.eval 1 : ℕ)) ∧
  (∀ m : ℕ, ((2 * (l.filter (· ≤ m)).length ≥ l.length) ∧
      ∀ j < m, 2 * (l.filter (· ≤ j)).length < l.length) ↔
    (2 * (∑ j ∈ Finset.range (m+1), p.coeff j) ≥ p.eval 1 ∧
      ∀ j < m, 2 * (∑ t ∈ Finset.range (j+1), p.coeff t) < p.eval 1)) ∧
  (∀ m : ℕ, (∀ j, l.count j ≤ l.count m) ↔
    ∀ j ≤ p.natDegree, p.coeff j ≤ p.coeff m) := by sorry
end OMA.S_mo_480800
