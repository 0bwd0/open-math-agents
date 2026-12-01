import Mathlib

/-!
# Generating Subsets of a Multiset in Ascending Order of the Sums of the Elements of the Subset
[Source](https://mathoverflow.net/questions/315352)
-/

namespace OMA.S_mo_315352

/-- Merge two lists of `(subset, sum)` pairs sorted by their cached sum, returning the merged
list together with the exact number of sum comparisons performed. -/
def mergeCount {α : Type*} [LinearOrder α] :
    List (List α × α) → List (List α × α) → List (List α × α) × ℕ
  | [], ys => (ys, 0)
  | xs, [] => (xs, 0)
  | x :: xs, y :: ys =>
    if x.2 ≤ y.2 then
      let r := mergeCount xs (y :: ys)
      (x :: r.1, r.2 + 1)
    else
      let r := mergeCount (x :: xs) ys
      (y :: r.1, r.2 + 1)
termination_by xs ys => xs.length + ys.length

/-- Incremental merge algorithm generating all combinations (sublists, preserving multiset
multiplicity) of `a` together with their sums in ascending order, while counting the exact
number of sum comparisons performed. -/
def genSubsetsBySum {α : Type*} [AddCommMonoid α] [LinearOrder α] :
    List α → List (List α × α) × ℕ
  | [] => ([([], 0)], 0)
  | a :: as =>
    let r := genSubsetsBySum as
    let shifted := r.1.map fun p => (a :: p.1, a + p.2)
    let m := mergeCount r.1 shifted
    (m.1, r.2 + m.2)

theorem main :
    ∀ {α : Type*} [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α] (a : List α),
      let res := genSubsetsBySum a
      (res.1.map Prod.fst).Perm a.sublists ∧
      (∀ p ∈ res.1, p.2 = p.1.sum) ∧
      (res.1.map Prod.snd).Pairwise (· ≤ ·) ∧
      res.2 + a.length + 2 ≤ 2 ^ (a.length + 1) := by
  sorry

end OMA.S_mo_315352
