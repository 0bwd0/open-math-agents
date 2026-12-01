import Mathlib

/-! # Is there a useful Galois connection between Languages and Grammars?
https://mathoverflow.net/questions/132793

Use grammars specified by forbidden contiguous factors. Both grammars and
languages are ordered by inclusion, reversing the latter for the adjunction.
-/
namespace OMA.S_mo_132793

universe u
variable {α : Type u}

def permitted (G : Set (List α)) : OrderDual (Set (List α)) :=
  {w | ∀ p ∈ G, ¬ List.IsInfix p w}

def restrictions (L : OrderDual (Set (List α))) : Set (List α) :=
  {p | ∀ w ∈ (OrderDual.ofDual L), ¬ List.IsInfix p w}

theorem main : ∀ α : Type u, GaloisConnection (@permitted α) (@restrictions α) ∧
    ∀ L : Set (List α), OrderDual.ofDual (permitted (restrictions (OrderDual.toDual L))) =
      {v | ∃ w ∈ L, List.IsInfix v w} := by sorry

end OMA.S_mo_132793
