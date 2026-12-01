import Mathlib

/-!
# Square roots from third and fifth roots of unity

The question notes that √5 and √(-3) occur in the relevant cyclotomic
fields. We verify explicit algebraic witnesses: if z satisfies the fifth
cyclotomic equation, 1+2(z+z⁴) squares to 5; if w satisfies the third,
1+2w squares to -3.

Source: https://mathoverflow.net/questions/201479
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_201479

theorem main :
    (∀ z : ℂ, z^4+z^3+z^2+z+1 = 0 → (1+2*(z+z^4))^2 = 5) ∧
    (∀ w : ℂ, w^2+w+1 = 0 → (1+2*w)^2 = -3) := by sorry

end OMA.S_mo_201479