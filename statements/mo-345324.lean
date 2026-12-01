import Mathlib

/-!
# Large expanding subgraphs of the hypercube

Source: https://mathoverflow.net/questions/345324
Credit: @lozeio, @MBMMurad (earlier fixed-degree formulation in PR #130233)

The source asks about exponentially many vertices in the ambient dimension and
then allows the maximum degree and expansion to vary. We use edge expansion
and allow arbitrary subgraphs, as in the source discussion. For each fixed
exponential base above one, the ratio of maximum degree to edge expansion
must grow at least linearly with the dimension. The full cube realizes this
order with constant expansion. A degree-three family with a binary data word
and a moving position realizes it with bounded degree.
-/

namespace OMA.S_mo_345324

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Edge (n : ℕ) := Fin n × Word n

/-- The second endpoint of a cube edge, stored by its coordinate and its zero endpoint. -/
def upper {n : ℕ} (e : Edge n) : Word n := Function.update e.2 e.1 true

structure CubeSubgraph (n : ℕ) where
  vertices : Finset (Word n)
  edges : Finset (Edge n)
  valid : ∀ e ∈ edges, e.2 e.1 = false ∧ e.2 ∈ vertices ∧ upper e ∈ vertices

def boundary {n : ℕ} (H : CubeSubgraph n) (S : Finset (Word n)) : Finset (Edge n) :=
  H.edges.filter (fun e => decide (e.2 ∈ S) ≠ decide (upper e ∈ S))

def degree {n : ℕ} (H : CubeSubgraph n) (x : Word n) : ℕ :=
  (H.edges.filter (fun e => e.2 = x ∨ upper e = x)).card

def Expands {n : ℕ} (H : CubeSubgraph n) (h : ℝ) : Prop :=
  ∀ S ⊆ H.vertices, 2*S.card ≤ H.vertices.card → h*(S.card : ℝ) ≤ (boundary H S).card

end OMA.S_mo_345324

namespace OMA.S_mo_345324

theorem main :
    (∀ c : ℝ, 1 < c → ∃ a : ℝ, 0 < a ∧
      ∀ {n : ℕ} (G : CubeSubgraph n) {h : ℝ} (D : ℕ), 0 < h → Expands G h →
        c^n ≤ (G.vertices.card : ℝ) → (∀ x ∈ G.vertices, degree G x ≤ D) → a*n*h ≤ D) ∧
    (¬ ∃ (D : ℕ) (h c : ℝ), 0 < h ∧ 1 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∃ G : CubeSubgraph n, c^n ≤ (G.vertices.card : ℝ) ∧
        (∀ x ∈ G.vertices, degree G x ≤ D) ∧ Expands G h) ∧
    (∀ n : ℕ, ∃ G : CubeSubgraph n, G.vertices.card = 2^n ∧
      (∀ x ∈ G.vertices, degree G x ≤ n) ∧ Expands G 1) ∧
    (∀ k : ℕ, ∃ G : CubeSubgraph (k+k), G.vertices.card = 2^k*(k+1) ∧
      (∀ x ∈ G.vertices, degree G x ≤ 3) ∧ Expands G (1/(4*((k:ℝ)+1)))) := by
  sorry

end OMA.S_mo_345324
