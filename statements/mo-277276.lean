import Mathlib
/-! # Moving subsets of bipartite graph
https://mathoverflow.net/questions/277276

`N` lists right neighbors. `U` may be the whole two-step boundary, or its difference with `S` for genuine exchanges. We count ordered choices (v,u). -/
namespace OMA.S_mo_277276
open Finset
theorem main : ∀ {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (N : L → Finset R) (dL dR : ℕ), Fintype.card R < Fintype.card L → 0 < dL → dL < dR →
    (∀ x, (N x).card = dL) → (∀ y, (univ.filter (fun x => y ∈ N x)).card = dR) →
    ∀ (S U : Finset L), (∀ u ∈ U, ∃ y ∈ N u, y ∈ S.biUnion N) →
    ((S ×ˢ U).filter (fun p => (((insert p.2 S).erase p.1).biUnion N).card = (S.biUnion N).card)).card =
      ∑ v ∈ S, (U.filter (fun u => let C := (S.erase v).biUnion N
        (if u = v then 0 else (N u \ C).card) = (N v \ C).card)).card ∧
    S.card * dL ≤ (S.biUnion N).card * dR := by sorry
end OMA.S_mo_277276
