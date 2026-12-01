import Mathlib

/-! # Analytic eigenvalue localization for the factorially scaled Vandermonde matrix
https://mathoverflow.net/questions/145062 -/
namespace OMA.S_mo_145062

noncomputable def B (n : ℕ) (w : ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun r c => (w * (c.val : ℂ)) ^ r.val / r.val.factorial

/-- A tunable family of disks for the spectrum with the known root 1 removed.
The scaling parameter may be chosen separately for each localization test. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ w z : ℂ, z ≠ 1 →
    (∃ v : Fin (n+1) → ℂ, v ≠ 0 ∧ (B n w).mulVec v = z • v) →
    ∀ t : ℝ, 0 < t → ∃ i : Fin n,
    ‖z - (w * ((i.val+1 : ℕ) : ℂ))^(i.val+1) / (i.val+1).factorial‖ ≤
      ∑ j ∈ Finset.univ.erase i,
        (‖w‖ * ((j.val+1 : ℕ) : ℝ))^(i.val+1) / (i.val+1).factorial *
          (t ^ j.val / t ^ i.val) := by sorry
end OMA.S_mo_145062
