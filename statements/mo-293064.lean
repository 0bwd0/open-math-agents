import Mathlib

/-!
# Maximum number of edges on $2^{k-1}+s$ vertices of a $k$-dimensional cube?
[Source](https://mathoverflow.net/questions/293064)
-/

namespace OMA.S_mo_293064

/-- The $k$-dimensional hypercube graph $Q_k$ on $\{0,1\}^k$. -/
def cubeGraph (k : ℕ) : SimpleGraph (Fin k → Bool) where
  Adj x y := (Finset.univ.filter fun i => x i ≠ y i).card = 1
  symm := ⟨fun x y h => by simpa [ne_comm] using h⟩
  loopless := ⟨fun x h => by simp at h⟩

/-- Number of $1$-bits in the binary representation of `n`. -/
def bitWeight : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + bitWeight ((n + 1) / 2)

/-- Hart's edge-isoperimetric bound: maximum number of edges on `m` vertices of $Q_k$. -/
def hartEdges (m : ℕ) : ℕ := ∑ j ∈ Finset.range m, bitWeight j

theorem main :
    ∀ (k s : ℕ), Even k → 1 ≤ s → s ≤ 2 ^ (k - 1) - 1 →
      (∀ (H : (cubeGraph k).Subgraph),
        H.verts.ncard = 2 ^ (k - 1) + s →
        H.edgeSet.ncard ≤ hartEdges (2 ^ (k - 1) + s)) ∧
      (∃ (H : (cubeGraph k).Subgraph),
        H.verts.ncard = 2 ^ (k - 1) + s ∧
        H.edgeSet.ncard = hartEdges (2 ^ (k - 1) + s)) ∧
      hartEdges (2 ^ (k - 1) + s) = (k - 1) * 2 ^ (k - 2) + s + hartEdges s ∧
      (6 ≤ k → s = 1 →
        hartEdges (2 ^ (k - 1) + 1) <
          Nat.floor (((2 ^ (k - 1) + 1 : ℝ) * Real.logb 2 (2 ^ (k - 1) + 1)) / 2)) := by
  sorry

end OMA.S_mo_293064
