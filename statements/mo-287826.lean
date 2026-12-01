import Mathlib
/-! # Multivariate solution to Lambert W / product-log function
https://mathoverflow.net/questions/287826

For an invertible coefficient matrix (represented by its linear equivalence), the entire solution set is parametrized by the real Lambert W values of one scalar argument, i.e. the real preimages under `w ↦ w * exp w`. The exponential form avoids division by the coupling coefficient.
-/
namespace OMA.S_mo_287826
theorem main : ∀ (n : ℕ) (_ : 0 < n) (C : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (a b θ x : Fin n → ℝ),
  let A := θ ⬝ᵥ C.symm a
  let k := θ ⬝ᵥ C.symm b
  a - Real.exp (θ ⬝ᵥ x) • b - C x = 0 ↔ ∃ w : ℝ,
    w * Real.exp w = k * Real.exp A ∧
    x = C.symm a - Real.exp (A - w) • C.symm b := by sorry
end OMA.S_mo_287826
