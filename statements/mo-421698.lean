import Mathlib

/-!
# Translating three polynomials over the field with three elements

The question gives three examples of how the transformation X ↦ 1 - X
acts on the indicated polynomials over the field with three elements. We
verify those polynomial identities.

Source: https://mathoverflow.net/questions/421698
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_421698

open Polynomial

theorem main :
    ((1 - X)^2 - (1 - X) - 1 : (ZMod 3)[X]) = X^2 - X - 1 ∧
    ((1 - X)^2 + (1 - X) - 1 : (ZMod 3)[X]) = X^2 + 1 ∧
    ((1 - X)^2 + 1 : (ZMod 3)[X]) = X^2 + X - 1 := by sorry

end OMA.S_mo_421698