import Mathlib
/-! # Convergence of the relaxation method for every parameter in the relevant disk
https://mathoverflow.net/questions/39514
-/
namespace OMA.S_mo_39514
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
noncomputable def D {n} (A : Mat n) : Mat n := Matrix.diagonal (fun i => A i i)
noncomputable def E {n} (A : Mat n) : Mat n := fun i j => if j < i then -A i j else 0
noncomputable def F {n} (A : Mat n) : Mat n := fun i j => if i < j then -A i j else 0
noncomputable def L {n} (A : Mat n) (w : ℂ) : Mat n := (D A - w • E A)⁻¹ * ((1-w) • D A + w • F A)
/-- A half-plane location test on the roots of the weighted Jacobi pencil, independent of any relaxation parameter. -/
theorem main : ∀ (n : ℕ) (_ : 0 < n) (A : Mat n), (∀ i, A i i ≠ 0) →
  ( (∀ w : ℂ, ‖w-1‖ < 1 → ∀ t ∈ spectrum ℂ (L A w), ‖t‖ < 1) ↔
    A.det ≠ 0 ∧ ∀ t : ℂ, 1 ≤ ‖t‖ → t ≠ 1 → ∀ u : ℂ,
      (u • D A - (t • E A + F A)).det = 0 → ‖1-u‖ ≤ ‖t-u‖ ) := by sorry
end OMA.S_mo_39514
