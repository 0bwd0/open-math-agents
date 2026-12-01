import Mathlib

/-!
For the question's odd partitions of the 2-vector (4,4), there are exactly
three partitions. The four coordinates count the possible odd parts (1,1),
(1,3), (3,1), and (3,3); no other odd part can occur.

Source: https://mathoverflow.net/questions/224253
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_224253

theorem main :
    Fintype.card {v : Fin 5 × Fin 5 × Fin 5 × Fin 5 //
      (v.1 : ℕ) + v.2.1 + 3 * v.2.2.1 + 3 * v.2.2.2 = 4 ∧
      (v.1 : ℕ) + 3 * v.2.1 + v.2.2.1 + 3 * v.2.2.2 = 4} = 3 := by sorry

end OMA.S_mo_224253