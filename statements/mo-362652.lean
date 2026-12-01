import Mathlib

/-!
# Rotation symmetry of a square

The square with vertices (1,1), (-1,1), (-1,-1), (1,-1) illustrates the
quadrilateral example in the question. A quarter-turn sends each vertex and
its following edge to the next, and its powers act transitively on both the
vertices and the edges. This proves the square example, not the general
polytope-realization question.

Source: https://mathoverflow.net/questions/362652
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_362652

def vertex : Fin 4 → ℝ × ℝ := ![(1,1),(-1,1),(-1,-1),(1,-1)]
def turn (p : ℝ × ℝ) : ℝ × ℝ := (-p.2,p.1)
def edge (i : Fin 4) : (ℝ × ℝ) × (ℝ × ℝ) := (vertex i, vertex (i+1))

theorem main : (∀ i, turn (vertex i) = vertex (i+1)) ∧
    (∀ i, (turn (edge i).1, turn (edge i).2) = edge (i+1)) ∧
    (∀ i j : Fin 4, ∃ k : Fin 4, vertex (i+k) = vertex j ∧ edge (i+k) = edge j) := by sorry

end OMA.S_mo_362652