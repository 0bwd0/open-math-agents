import OMAStatements.S_mo_299522

open OMA.S_mo_299522

namespace ThreeVertices

def adjacency (a b c : Bool) : Fin 3 → Fin 3 → Bool :=
  ![![false, a, b], ![a, false, c], ![b, c, false]]

lemma counts : ∀ a b c : Bool,
    (∀ i, triangles (adjacency a b c) i = 0) ∨
    (∀ i, triangles (adjacency a b c) i = 1) := by
  decide

end ThreeVertices

theorem OMA.solution : type_of% @OMA.S_mo_299522.main := by
  intro E diag symm
  have h : E = ThreeVertices.adjacency (E 0 1) (E 0 2) (E 1 2) := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [ThreeVertices.adjacency, diag, symm 1 0, symm 2 0, symm 2 1]
  exact h.symm ▸ ThreeVertices.counts _ _ _
