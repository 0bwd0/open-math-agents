import Mathlib
/-! # Converse of existence of minimizers
https://mathoverflow.net/questions/461691 -/
namespace OMA.S_mo_461691
universe u
theorem main : ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V], (∀ K : Set V, K.Nonempty → Convex ℝ K → IsClosed K → ∃! x : V, x ∈ K ∧ ∀ y ∈ K, ‖x‖ ≤ ‖y‖) → CompleteSpace V := by sorry
end OMA.S_mo_461691
