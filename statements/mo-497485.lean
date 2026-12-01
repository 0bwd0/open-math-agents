import Mathlib
/-! # Bypassing Brouwer in the Hartman–Grobman argument
https://mathoverflow.net/questions/497485

In adapted product coordinates, every continuous bounded-displacement semiconjugacy
from the perturbed dynamics to the linear dynamics is surjective.
-/
namespace OMA.S_mo_497485
open scoped NNReal

def diag {S U : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (a : S ≃L[ℝ] S) (b : U ≃L[ℝ] U) (x : S × U) : S × U := (a x.1, b x.2)

theorem main : ∀ (S U : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    (a : S ≃L[ℝ] S) (b : U ≃L[ℝ] U) (q L : ℝ≥0),
    LipschitzWith q a → LipschitzWith q b.symm → q + L < 1 →
    ∀ (ψ h : S × U → S × U), ψ 0 = 0 → LipschitzWith L ψ → (∃ M, ∀ x, ‖ψ x‖ ≤ M) →
    Continuous h → (∃ M, ∀ x, ‖h x - x‖ ≤ M) →
    (∀ x, h (diag a b x + ψ x) = diag a b (h x)) → Function.Surjective h := by sorry
end OMA.S_mo_497485
