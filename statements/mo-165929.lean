import Mathlib

/-!
# Fibers need not persist under smooth convergence

For any nonzero continuous linear functional φ on a real normed space, the
linear maps fₜ = tφ converge to zero in operator norm. Their higher
derivatives vanish, so this is the linear example of the smooth convergence
on bounded balls considered in the question. For t > 0 their zero fibers
are ker φ, while the limiting zero fiber is the whole space. We formalize
operator-norm convergence and a point witnessing the strict difference.

Source: https://mathoverflow.net/questions/165929
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_165929

open Filter
open scoped Topology

theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E →L[ℝ] ℝ) (x : E), φ x ≠ 0 →
    Tendsto (fun t : ℝ => t • φ) (𝓝 0) (𝓝 0) ∧
    (∀ t : ℝ, 0 < t → (t • φ) x ≠ 0) ∧ (0 : E →L[ℝ] ℝ) x = 0 := by sorry

end OMA.S_mo_165929