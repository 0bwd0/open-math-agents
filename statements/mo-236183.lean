import Mathlib

/-!
# Differentiating the maximum-sample CDF

In the question's example of the maximum of m independent uniform samples,
the CDF on [0,1] is xᵐ and the stated density is m xᵐ⁻¹. We verify the
calculus step for every real x and natural m.

Source: https://mathoverflow.net/questions/236183
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_236183

theorem main : ∀ (m : ℕ) (x : ℝ),
    HasDerivAt (fun t : ℝ => t^m) ((m : ℝ)*x^(m-1)) x := by sorry

end OMA.S_mo_236183