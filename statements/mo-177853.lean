import Mathlib

/-! # Decreasing sequence of closed convex sets in a Banach space
https://mathoverflow.net/questions/177853

A sufficient condition is vanishing ball measure of noncompactness: at each
positive radius some member of the sequence admits a finite ball cover.
-/
namespace OMA.S_mo_177853
open Set

theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (C : ℕ → Set E), Antitone C → (∀ n, (C n).Nonempty) →
    (∀ n, IsClosed (C n)) → (∀ n, Convex ℝ (C n)) →
    (∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (s : Finset E), C n ⊆ ⋃ a ∈ s, Metric.ball a ε) →
    (⋂ n, C n).Nonempty := by sorry

end OMA.S_mo_177853
