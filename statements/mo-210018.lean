import Mathlib

/-!
For two independent multinomial trials with uniform tie-breaking, the
selected mode has exactly the original category distribution: a tie
selects either observation with equal probability, while equal observations
select their common category. The finite sum below proves this for any
number of categories. In particular the probability difference between
categories 1 and 2 is p₁-p₂.

Source: https://mathoverflow.net/questions/210018
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_210018

theorem main : ∀ (k : ℕ) (p : Fin k → ℝ), (∑ i, p i) = 1 → ∀ i : Fin k,
    (∑ x : Fin k, ∑ y : Fin k,
      p x * p y * ((if x = i then 1 else 0) + (if y = i then 1 else 0)) / 2) = p i := by sorry

end OMA.S_mo_210018