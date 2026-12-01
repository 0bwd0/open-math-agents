import Mathlib

/-!
# Anticommutative unital rings

As a structural observation relevant to factorization in anticommutative
rings, we show that an associative unital ring satisfying xy = -yx for all
x and y has 2 = 0 and is commutative.

Source: https://mathoverflow.net/questions/426463
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_426463

theorem main : ∀ (R : Type) [Ring R],
    (∀ x y : R, x*y = -(y*x)) → (2 : R) = 0 ∧ ∀ x y : R, x*y = y*x := by sorry

end OMA.S_mo_426463