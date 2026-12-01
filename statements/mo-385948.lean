import Mathlib
/-! # Bunch of matrices with vanishing permanents
https://mathoverflow.net/questions/385948
-/
namespace OMA.S_mo_385948
/-- Edge of the pivot graph: at row position k the rank of the prefix of
this two-column array increases. The test only involves vectors of length two. -/
def Pivot {p n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod p))
    (r : Equiv.Perm (Fin n)) (k j : Fin n) : Prop :=
  ∃ x y : ZMod p, (∀ i < k, A (r i) j * x + B (r i) j * y = 0) ∧
    A (r k) j * x + B (r k) j * y ≠ 0
/-- Usable necessary condition: for every ordering of the rows the bipartite
pivot graph (columns versus row positions) lacks a perfect matching. -/
theorem main : ∀ (p n : ℕ) [Fact p.Prime], 5 ≤ p → 0 < n →
  ∀ A B : Matrix (Fin n) (Fin n) (ZMod p), A.det ≠ 0 → B.det ≠ 0 →
  (∀ l m : Fin n → ZMod p, (A * Matrix.diagonal l + B * Matrix.diagonal m).permanent = 0) →
  ∀ r : Equiv.Perm (Fin n), ¬ ∃ s : Equiv.Perm (Fin n), ∀ j, Pivot A B r (s j) j := by sorry
end OMA.S_mo_385948
