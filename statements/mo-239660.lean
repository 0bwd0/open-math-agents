import Mathlib

/-!
For G(3,p) from the random graph model in the question, the three possible
edges give eight graphs. Exactly 1, 3, 3 and 1 of them have respectively
0, 1, 2 and 3 edges. Consequently the probability of having exactly one
edge is 3p(1-p)², and the probability of an edge is 1-(1-p)³.

Source: https://mathoverflow.net/questions/239660
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_239660

theorem main :
    (Finset.univ.filter (fun s : Finset (Fin 3) => s.card = 0)).card = 1 ∧
    (Finset.univ.filter (fun s : Finset (Fin 3) => s.card = 1)).card = 3 ∧
    (Finset.univ.filter (fun s : Finset (Fin 3) => s.card = 2)).card = 3 ∧
    (Finset.univ.filter (fun s : Finset (Fin 3) => s.card = 3)).card = 1 ∧
    ∀ p : ℝ, 3 * p * (1 - p) ^ 2 + 3 * p ^ 2 * (1 - p) + p ^ 3 = 1 - (1 - p) ^ 3 := by sorry

end OMA.S_mo_239660