import Mathlib

/-!
# A linear lower bound for the real hyperbolic-cosine sums

For the real-valued version of the sums in the question, with any real shift c
(including the cases where the displayed arccoth is real), every summand is at
least one. Thus the nth partial sum is at least n and cannot converge to a
finite limit.

Source: https://mathoverflow.net/questions/226014
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_226014

theorem main : ∀ (n : ℕ) (z c : ℝ),
    (n : ℝ) ≤ ∑ j ∈ Finset.Icc 1 n,
      Real.sqrt ((n : ℝ)/(j : ℝ)) * Real.cosh (z * Real.log ((n : ℝ)/(j : ℝ)) - c) := by sorry

end OMA.S_mo_226014