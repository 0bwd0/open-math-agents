import Mathlib

/-! # Can a polytopal graph be centrally symmetric in more than one way?
https://mathoverflow.net/questions/439787 -/
namespace OMA.S_mo_439787

def score {d : ℕ} (w x : Fin d → ℝ) : ℝ := ∑ k, w k * x k

/-- A list of all vertices, specifying the polytope by its convex hull. -/
def Vertices {n d : ℕ} (p : Fin n → Fin d → ℝ) : Prop :=
  Function.Injective p ∧ ∀ i, ∃ w, ∀ j, j ≠ i → score w (p j) < score w (p i)

/-- The segment is an edge iff a linear functional exposes exactly its endpoints among the vertices. -/
def Edge {n d : ℕ} (p : Fin n → Fin d → ℝ) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∃ w, score w (p i) = score w (p j) ∧ ∀ k, k ≠ i → k ≠ j → score w (p k) < score w (p i)

def Centered {n d : ℕ} (p : Fin n → Fin d → ℝ) : Prop := ∀ i, ∃ j, p j = -p i

theorem main : ∀ (n d e : ℕ), 2 ≤ n → 0 < d → 0 < e →
  ∀ (p : Fin n → Fin d → ℝ) (q : Fin n → Fin e → ℝ), Vertices p → Vertices q → Centered p → Centered q →
  ∀ f : Equiv.Perm (Fin n), (∀ i j, Edge p i j ↔ Edge q (f i) (f j)) →
  ∀ i j, p j = -p i → q (f j) = -q (f i) := by sorry
end OMA.S_mo_439787
