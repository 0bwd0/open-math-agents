import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

/-!
# Diwan's proposed extension to nonplanar cubic bipartite graphs

In a finite connected cubic bipartite graph, any two specified distinct edges
belong to the same cycle of some spanning 2-factor. This is the bipartite
extension in Section 1 and Section 5 of https://arxiv.org/abs/2110.12584,
not the separate conjecture for planar cubic graphs without bipartiteness.
-/

namespace OMA.S_arxiv_2110_12584_bipartite

/-- Labelled undirected edges. Endpoint order is immaterial; distinct edge
labels can have the same endpoints, so parallel edges are allowed. -/
abbrev Endpoints (n m : ℕ) := Fin m → Fin n × Fin n

def incident {n m : ℕ} (ends : Endpoints n m) (e : Fin m) (v : Fin n) : Prop :=
  (ends e).1 = v ∨ (ends e).2 = v

def joins {n m : ℕ} (ends : Endpoints n m) (e : Fin m) (u v : Fin n) : Prop :=
  ends e = (u, v) ∨ ends e = (v, u)

/-- Every nonempty proper vertex subset is crossed by some edge. -/
def Connected {n m : ℕ} (ends : Endpoints n m) : Prop :=
  0 < n ∧ ∀ S : Finset (Fin n), S.Nonempty → S.card < n →
    ∃ e : Fin m, ∃ u ∈ S, ∃ v ∉ S, joins ends e u v

def Bipartite {n m : ℕ} (ends : Endpoints n m) : Prop :=
  ∃ color : Fin n → Bool, ∀ e, color (ends e).1 ≠ color (ends e).2

noncomputable def degreeWithin {n m : ℕ} (ends : Endpoints n m)
    (edges : Finset (Fin m)) (v : Fin n) : ℕ := by
  classical
  exact
  ((edges.filter (fun e => incident ends e v))).card

def next {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- A simple cycle with distinct vertices and distinct edge labels, including
two-edge cycles formed by parallel edges. -/
def OnSameCycle {n m : ℕ} (ends : Endpoints n m) (factor : Finset (Fin m))
    (e f : Fin m) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∃ vertices : Fin k ↪ Fin n, ∃ edges : Fin k ↪ Fin m,
    (∀ i, edges i ∈ factor ∧ joins ends (edges i) (vertices i) (vertices (next i))) ∧
    (∃ i, edges i = e) ∧ (∃ j, edges j = f)

theorem main :
∀ {n m : ℕ} (ends : Endpoints n m)
    (_hConn : Connected ends) (_hBip : Bipartite ends)
    (_hCubic : ∀ v, degreeWithin ends Finset.univ v = 3)
    (e f : Fin m) (_hef : e ≠ f),
    ∃ factor : Finset (Fin m), (∀ v, degreeWithin ends factor v = 2) ∧
      OnSameCycle ends factor e f := by

  sorry

end OMA.S_arxiv_2110_12584_bipartite
