import Mathlib

/-!
For arbitrary masses and one coordinate of an n-body configuration, the
mass-weighted sum of squared pairwise differences equals twice the total
mass times the weighted second moment minus twice the squared weighted
first moment. Applying this identity to each coordinate relates the
question's distance matrix to the center-of-mass moment of inertia.

Source: https://mathoverflow.net/questions/237784
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_237784

theorem main : ∀ (n : ℕ) (m x : Fin n → ℝ),
    (∑ i, ∑ j, m i * m j * (x i - x j) ^ 2) =
    2 * ((∑ i, m i) * (∑ i, m i * x i ^ 2) - (∑ i, m i * x i) ^ 2) := by sorry

end OMA.S_mo_237784