import Mathlib
/-! # Normalized Laplacian matrix versus walk Laplacian matrix
https://mathoverflow.net/questions/349145 -/
namespace OMA.S_mo_349145
open Matrix
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
noncomputable def deg {n} (A : Mat n) (i : Fin n) := ∑ j, A i j
noncomputable def W {n} (A : Mat n) : Mat n := fun i j => A i j / deg A i
noncomputable def S {n} (A : Mat n) : Mat n := fun i j => A i j / (Real.sqrt (deg A i) * Real.sqrt (deg A j))
noncomputable def path : Mat 3 := !![0,1,0;1,0,1;0,1,0]
theorem main : (∀ (n : ℕ) (A : Mat n), 0 < n → (∀ i j, A i j = A j i) → (∀ i j, 0 ≤ A i j) → (∀ i, 0 < deg A i) →
    (∀ i, ∑ j, W A i j = 1) ∧ (∀ i j, S A i j = S A j i) ∧
    S A = diagonal (fun i => Real.sqrt (deg A i)) * W A * diagonal (fun i => (Real.sqrt (deg A i))⁻¹) ∧
    (∀ i, ∑ j, S A i j * Real.sqrt (deg A j) = Real.sqrt (deg A i))) ∧
    (∑ j, S path 0 j) ≠ 1 := by sorry
end OMA.S_mo_349145
