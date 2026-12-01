import Mathlib

/-!
# Equal sums of one square

The question asks for bounds on the number of pairs of p-tuples with
equal sums of squares and coordinates in {0,...,n-1}. In the special
case p = 1, the number is exactly n, since nonnegative squares are
injective.

Source: https://mathoverflow.net/questions/181316
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_181316

theorem main : ∀ n : ℕ,
    (((Finset.range n).product (Finset.range n)).filter
      (fun p => p.1^2 = p.2^2)).card = n := by sorry

end OMA.S_mo_181316