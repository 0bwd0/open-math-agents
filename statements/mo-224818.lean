import Mathlib

/-!
For the independent-coordinate replacement construction in the question,
the regression formula includes the common mean μ. Averaging over the
uniformly chosen replacement index gives (1-1/n)S + μ. Thus the stated
formula without the extra term requires centered variables.

Source: https://mathoverflow.net/questions/224818
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_224818

theorem main : ∀ (n : ℕ) (a : Fin n → ℝ) (μ : ℝ), n ≠ 0 →
    (∑ i : Fin n, ((∑ j : Fin n, a j) - a i + μ)) / n =
      (1 - 1 / (n : ℝ)) * (∑ j : Fin n, a j) + μ := by sorry

end OMA.S_mo_224818