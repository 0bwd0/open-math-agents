import Mathlib

namespace OMA.S_mo_361613

/-- The standard row-by-row labelling of an `m` by `n` grid is injective;
its horizontal edges have label difference 1 and its vertical edges have
label difference `n`. This gives the elementary width-`n` upper bound for
the rectangular grid in MathOverflow 361613; it does not address arbitrary
subgraphs or the optimal square-root bound.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (m n : ℕ),
    Function.Injective (fun p : Fin m × Fin n => p.1.val * n + p.2.val) ∧
    (∀ i j : ℕ, i*n + (j+1) = (i*n+j)+1) ∧
    (∀ i j : ℕ, (i+1)*n+j = (i*n+j)+n) := by
  sorry

end OMA.S_mo_361613
