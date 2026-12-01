import Mathlib

/-! # Keep doing it: generalized Catalan
https://mathoverflow.net/questions/271076
-/
namespace OMA.S_mo_271076

/-- Residual multidegree after taking a letter of colour `i` carrying a tree
with `s` internal nodes (the letter itself costs one). -/
def rest {k : ℕ} (a : Fin k → ℕ) (i : Fin k) (s : Fin (a i)) : Fin k → ℕ :=
  Function.update a i (a i - (s.val + 1))

/-- A word of tree-decorated colours ending in a forest (one final plane
binary tree of each colour), of total multidegree `a`. The left summand
terminates the word; the right summand prepends a decorated letter. -/
def Words {k : ℕ} (a : Fin k → ℕ) : Type :=
  ((i : Fin k) → ↥(BinaryTree.treesOfNumNodesEq (a i))) ⊕
    (Σ i : Fin k, Σ s : Fin (a i), ↥(BinaryTree.treesOfNumNodesEq s.val) × Words (rest a i s))
termination_by ∑ i, a i
decreasing_by
  unfold rest
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  have h := Finset.sum_update_of_mem (Finset.mem_univ i) a (a i)
  rw [Function.update_eq_self] at h
  omega

/-- Coefficient equation obtained by multiplying the series by
`1 - ∑ xᵢ C(xᵢ)`: the term indexed by `i,s` uses degree `s+1` of colour `i`. -/
def CatalanEquation {k : ℕ} (c : (Fin k → ℕ) → ℕ) : Prop :=
  ∀ a, c a = (∏ i, catalan (a i)) + ∑ i, ∑ s : Fin (a i),
    catalan s.val * c (rest a i s)

theorem main : ∀ k : ℕ, CatalanEquation (k := k) (fun a => Nat.card (Words a)) ∧
    ∀ c, CatalanEquation (k := k) c → ∀ a, c a = Nat.card (Words a) := by sorry
end OMA.S_mo_271076
