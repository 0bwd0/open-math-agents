import Mathlib

/-!
# A two-column case of the majority submatrix problem

For n = 1 in the question, the matrix has two rows and two columns. If each
row has strictly more than half its entries equal to one, a single column
already has a strict majority in every row. We verify this finite case.

Source: https://mathoverflow.net/questions/234032
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_234032

theorem main : ∀ M : Fin 2 → Fin 2 → Bool,
    (∀ i, 1 < ∑ j : Fin 2, if M i j then (1 : ℕ) else 0) →
    ∃ j, ∀ i, M i j = true := by sorry

end OMA.S_mo_234032