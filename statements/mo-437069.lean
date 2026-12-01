import Mathlib

/-! # A branching bound for reachable vertices
In a finite graph of maximum degree at most k, the number of vertices
reachable within r steps is at most (k+1)^r. The recursively defined ball
includes the starting vertex and retains all earlier layers. This elementary
bound applies to regular graphs without assuming expansion or Ramanujan bounds.
Source: https://mathoverflow.net/questions/437069
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_437069

def ball {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : ℕ → Finset V
  | 0 => {v}
  | r+1 => ball G v r ∪ (ball G v r).biUnion (fun x => Finset.univ.filter (G.Adj x))

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ),
    (∀ x, (Finset.univ.filter (G.Adj x)).card ≤ k) →
    ∀ v r, (ball G v r).card ≤ (k+1)^r := by sorry

end OMA.S_mo_437069