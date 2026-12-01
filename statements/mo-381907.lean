import Mathlib

/-! # Equitable 4-colorings of planar triangulations
https://mathoverflow.net/questions/381907

A sufficient structural condition, not requiring a fixed embedding: start with a
four-clique, then attach disjoint four-cliques. The old neighbors of each new
block must lie in one old four-clique, with a perfect matching of nonedges
between the two cliques. In a triangulation one can, for example, grow such a
block inside any triangular face abc of an old tetrahedron: insert x in abc,
y in bcx, z in cxy, and w in xyz. -/

namespace OMA.S_mo_381907

variable {V : Type*}

def block (b : Fin 4 ↪ V) : Finset V := Finset.univ.map b

def tetra (G : SimpleGraph V) (b : Fin 4 ↪ V) : Prop :=
  ∀ i j, i ≠ j → G.Adj (b i) (b j)

inductive Layered [DecidableEq V] (G : SimpleGraph V) : Finset V → Prop where
  | seed (b : Fin 4 ↪ V) (cl : tetra G b) : Layered G (block b)
  | grow {s : Finset V} (old : Layered G s) (a b : Fin 4 ↪ V)
      (within : block a ⊆ s) (cl : tetra G a) (fresh : Disjoint s (block b))
      (newcl : tetra G b)
      (boundary : ∀ i v, v ∈ s → G.Adj (b i) v → ∃ j, j ≠ i ∧ v = a j) :
      Layered G (s ∪ block b)

theorem main : ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    Layered G Finset.univ → ∃ c : G.Coloring (Fin 4), ∀ i j : Fin 4,
      (Finset.univ.filter (fun v => c v = i)).card ≤
      (Finset.univ.filter (fun v => c v = j)).card + 1 := by sorry

end OMA.S_mo_381907
