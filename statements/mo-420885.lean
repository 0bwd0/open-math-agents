import Mathlib

/-!
# One-bit collision count over F₂

For n = k = 1 and q = 2 in the question, there are two possible 1 × 1
matrices S. Exactly one produces a collision between the inputs 0 and 1;
therefore the expected number of colliding outputs under a uniform S is 1/2.

Source: https://mathoverflow.net/questions/420885
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_420885

def HasCollision (s : ZMod 2) : Prop :=
  ∃ a b : Fin 2, a ≠ b ∧ s^a.val = s^b.val

theorem main :
    (Finset.univ.filter (fun s : ZMod 2 => s = 1)).card = 1 ∧
    (∀ s : ZMod 2, HasCollision s ↔ s = 1) := by sorry

end OMA.S_mo_420885