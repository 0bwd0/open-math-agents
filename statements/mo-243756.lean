import Mathlib
/-! # When is the regularized covariance factor a Euclidean contraction?
https://mathoverflow.net/questions/243756 -/
namespace OMA.S_mo_243756
open Matrix
open scoped Matrix.Norms.L2Operator
/-- An affine matrix test in the precision matrix of the regularizer. -/
noncomputable def test {p : ℕ} (S T : Matrix (Fin p) (Fin p) ℝ) :=
  1 + S * T⁻¹ + T⁻¹ * S

theorem main : ∀ (p : ℕ), 0 < p → ∀ (S T : Matrix (Fin p) (Fin p) ℝ),
    S.PosSemidef → T.PosDef → (‖S * (S + T)⁻¹‖ ≤ 1 ↔ (test S T).PosSemidef) := by sorry
end OMA.S_mo_243756
