import Mathlib

/-!
For the uniform matroid U₂(4), the four circuits are the complements of
singletons in a four-element ground set. The set of ordered cross-ratio
symbols W defined in the question has exactly 84 elements in this case.

Source: https://mathoverflow.net/questions/237441
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_237441

def circuit (i : Fin 4) : Finset (Fin 4) := Finset.univ.erase i

def W : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  Finset.univ.filter (fun p =>
    (circuit p.1 ∪ circuit p.2.1 ∪ circuit p.2.2.1 ∪ circuit p.2.2.2).card = 4 ∧
    p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧ p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2)

theorem main : W.card = 84 := by sorry

end OMA.S_mo_237441