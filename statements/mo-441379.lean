import Mathlib

/-!
# An 8-by-8 coloring with no monochromatic square

This explicit 2-coloring of an 8-by-8 integer grid contains no
axis-parallel monochromatic square of positive integer side length.
Consequently, the number f(2) in the question is greater than 8. The list
specifies the cells of the second color; all other cells have the first.

Source: https://mathoverflow.net/questions/441379
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_441379

def color (x y : Fin 8) : Bool :=
  ([(1,1),(1,3),(1,5),(1,7), (2,2),(2,3),(2,6),(2,7),
    (3,0),(3,4),(3,5),(3,6), (4,1),(4,3),(4,4),(4,6),
    (5,0),(5,1),(5,6),(5,7), (6,0),(6,2),(6,4),(6,5),(6,7),
    (7,0),(7,2),(7,3)] : List (Fin 8 × Fin 8)).contains (x,y)

theorem main : ∀ x y d : Fin 8, 0 < d.val →
    ∀ hx : x.val + d.val < 8, ∀ hy : y.val + d.val < 8,
    ¬(color x y = color ⟨x.val+d.val,hx⟩ y ∧
      color x y = color x ⟨y.val+d.val,hy⟩ ∧
      color x y = color ⟨x.val+d.val,hx⟩ ⟨y.val+d.val,hy⟩) := by sorry

end OMA.S_mo_441379