import Mathlib

/-!
# The exponent-one case of a congruence count
The question defines f(d,a) as the number of x in [1,d] with xᵃ ≡ 1 mod d.
For every d > 1, its exponent-one case is f(d,1) = 1.

Source: https://mathoverflow.net/questions/435062
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_435062

theorem main : ∀ d : ℕ, 1 < d →
    ((Finset.Icc 1 d).filter (fun x => x^1 % d = 1 % d)).card = 1 := by sorry

end OMA.S_mo_435062