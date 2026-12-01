import Mathlib

/-!
# Six tangent spheres from an octahedron

The question notes that regular polyhedra yield configurations of equal spheres
with a prescribed number of tangencies. For n = 4, we verify the six vertices
of a regular octahedron: each has four vertices at the minimum distance, and
all other vertices are at least that far away. Scaling these coordinates so
that the minimum distance is 2 gives six non-overlapping unit spheres.

Source: https://mathoverflow.net/questions/428945
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_428945

def point : Fin 6 → Fin 3 → ℤ :=
  ![![1,0,0], ![-1,0,0], ![0,1,0], ![0,-1,0], ![0,0,1], ![0,0,-1]]

def d2 (i j : Fin 6) : ℤ :=
  ∑ k : Fin 3, (point i k - point j k)^2

theorem main :
    (∀ i j : Fin 6, i ≠ j → 2 ≤ d2 i j) ∧
    (∀ i : Fin 6, (Finset.univ.filter (fun j => d2 i j = 2)).card = 4) := by sorry

end OMA.S_mo_428945