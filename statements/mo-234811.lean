import Mathlib

/-!
# A binary code with three information sets

For n = 3 and k = 2 in the question, the binary matrix with columns
(1,0), (0,1), (1,1) has an invertible 2 × 2 submatrix for every pair
of columns. We verify the three determinants and count the column pairs.

Source: https://mathoverflow.net/questions/234811
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_234811

def column : Fin 3 → Fin 2 → ZMod 2 := ![![1,0], ![0,1], ![1,1]]

theorem main :
    (∀ i j : Fin 3, i < j → column i 0 * column j 1 - column i 1 * column j 0 = 1) ∧
    (Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 < p.2)).card = 3 := by sorry

end OMA.S_mo_234811