import Mathlib
/-! # Looking for an algorithm that finds lowest cost linear subspace containing the vector
https://mathoverflow.net/questions/368287 -/
namespace OMA.S_mo_368287
abbrev Vec (n : ℕ) := Fin n → ℤ
def realVec {n : ℕ} (x : Vec n) : Fin n → ℝ := fun i => x i
def reduceAt {n : ℕ} (x : Vec n) (j : Fin n) (y : Vec n) : Vec n :=
  fun k => x j * y k - y j * x k
def test {n : ℕ} (xs : List (Vec n)) (u : Vec n) : Bool :=
  match xs with
  | [] => decide (u = 0)
  | x :: ys => match (List.finRange n).find? (fun j => decide (x j ≠ 0)) with
    | none => test ys u
    | some j => test (ys.map (reduceAt x j)) (reduceAt x j u)
termination_by xs.length

def options {n N : ℕ} (v : Fin N → Vec n) (u : Vec n) :=
  (List.finRange N).sublists.filter (fun s => test (s.map v) u)
def solve {n N : ℕ} (v : Fin N → Vec n) (u : Vec n) (c : Fin N → ℤ) :=
  @List.argmin _ ℤ Int.instLinearOrder.toPreorder Int.decLt (fun s => (s.map c).sum) (options v u)
def feasible {n N : ℕ} (v : Fin N → Vec n) (u : Vec n) (s : Finset (Fin N)) :=
  realVec u ∈ Submodule.span ℝ ((realVec ∘ v) '' (s : Set (Fin N)))

theorem main : ∀ (n N : ℕ) (v : Fin N → Vec n) (u : Vec n) (c : Fin N → ℤ),
  (∀ i, 0 < c i) → feasible v u Finset.univ →
  ∃ s, solve v u c = some s ∧ s.Nodup ∧ feasible v u s.toFinset ∧
    ∀ t, feasible v u t → (∑ i ∈ s.toFinset, c i) ≤ ∑ i ∈ t, c i := by sorry
end OMA.S_mo_368287
