import Mathlib
/-! # Asymptotically nilpotent Lie sets of matrices (Question 1)
https://mathoverflow.net/questions/432547 -/
namespace OMA.S_mo_432547
open Filter Topology
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def Stable {n : ℕ} (A : M n) : Prop := ∀ v : Fin n → ℝ,
  Tendsto (fun k : ℕ => (A ^ k).mulVec v) atTop (𝓝 0)
theorem main : ∀ n : ℕ, 0 < n → ∀ S : Set (M n), (∀ A ∈ S, Stable A) →
    (∀ A ∈ S, ∀ B ∈ S, A * B - B * A ∈ S) → ∃ P : (M n)ˣ,
    ∀ A ∈ S, ∀ i j : Fin n, j ≤ i → |((P : M n) * A * (↑(P⁻¹) : M n)) i j| < 1 := by sorry
end OMA.S_mo_432547
