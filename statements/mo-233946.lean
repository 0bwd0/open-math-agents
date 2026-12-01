import Mathlib

/-!
Translation changes only the zero Fourier coefficient of a polygon: the
zero mode gains n times the translation, while every mode with a nontrivial
nth-root frequency stays fixed. This formalizes the observation in the question.

Source: https://mathoverflow.net/questions/233946
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_233946

theorem main : ∀ (n : ℕ) (x : ℕ → ℂ) (c r : ℂ), r ^ n = 1 → r ≠ 1 →
    (∑ j ∈ Finset.range n, (x j + c) * r ^ j) =
      (∑ j ∈ Finset.range n, x j * r ^ j) ∧
    (∑ j ∈ Finset.range n, (x j + c)) =
      (∑ j ∈ Finset.range n, x j) + n * c := by sorry

end OMA.S_mo_233946