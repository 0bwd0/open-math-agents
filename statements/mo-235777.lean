import Mathlib

/-!
# A Bernoulli polynomial at a fourth root of unity

For the question about values of Bernoulli polynomials at roots of unity other
than ±1, we evaluate the first Bernoulli polynomial at i, and verify that i
is a fourth root of unity.

Source: https://mathoverflow.net/questions/235777
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_235777

theorem main : Complex.I^4 = 1 ∧
    Polynomial.eval₂ (algebraMap ℚ ℂ) Complex.I (Polynomial.bernoulli 1) =
      Complex.I - (1/2 : ℂ) := by sorry

end OMA.S_mo_235777