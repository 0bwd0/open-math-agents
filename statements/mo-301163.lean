import Mathlib
/-! # Is Quantum Mechanics (norm)-consistent?
https://mathoverflow.net/questions/301163 -/
namespace OMA.S_mo_301163
open Filter Topology
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable def dyad (v w z : E) : E := inner ℂ w z • v
/-- Finite-rank trace norm via its projective (nuclear) norm formula. -/
noncomputable def nuclear (A : E → E) : ℝ := sInf {c | ∃ (n : ℕ) (v w : Fin n → E), (∀ z, A z = ∑ i, dyad (v i) (w i) z) ∧ c = ∑ i, ‖v i‖ * ‖w i‖}
noncomputable def delta (U : E ≃ₗᵢ[ℂ] E) (v z : E) := dyad (U v) (U v) z - dyad v v z
/-- Homogeneous epsilon bounds express uniform convergence on the unit sphere. -/
theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E] (U : ℝ → E ≃ₗᵢ[ℂ] E), (∀ x, U 0 x = x) → (∀ s t x, U (s+t) x = U s (U t x)) → (∀ x, Tendsto (fun t => U t x) (𝓝 0) (𝓝 x)) → ((∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 0, ∀ x, ‖U t x - x‖ ≤ ε * ‖x‖) ↔ (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 0, ∀ x, nuclear (delta (U t) x) ≤ ε * ‖x‖ ^ 2)) := by sorry
end OMA.S_mo_301163
