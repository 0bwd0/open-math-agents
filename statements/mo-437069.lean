import Mathlib
/-! # Proportion of edges within a fraction of the diameter
https://mathoverflow.net/questions/437069

Universal tree-growth bound for the uniform target vertex in the final question.
The integer budget can in particular be the floor of a fraction of the diameter.
-/
namespace OMA.S_mo_437069
theorem main : ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (l : ℕ) (hl : 1 < l) (hreg : G.IsRegularOfDegree (l+1)) (v : V),
 (∀ r : ℕ, (((Finset.univ.filter (fun w => G.dist v w ≤ r)).card : ℝ) / Fintype.card V ≤ (1 + (l+1 : ℕ) * ∑ i ∈ Finset.range r, l^i : ℕ) / (Fintype.card V : ℝ))) ∧
 (∀ M p : ℕ, M.Prime → p.Prime → Fintype.card V = M^2*p → (((Finset.univ.filter (fun w => G.dist v w ≤ Nat.log l M)).card : ℝ) / Fintype.card V ≤ ((l+1 : ℕ) : ℝ) / ((l-1 : ℕ) * (M : ℝ) * p))) := by sorry
end OMA.S_mo_437069
