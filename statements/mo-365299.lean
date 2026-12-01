import Mathlib
/-! # Distance of two points in Grassmannian using Plücker coordinate
https://mathoverflow.net/questions/365299

Use ordered row tuples for alternating Plücker coordinates (repeated indices give zero).
The chart is indexed by any nonvanishing coordinate, independently for each point.
-/
namespace OMA.S_mo_365299
open Matrix
abbrev Frame (D q : ℕ) := Matrix (Fin D) (Fin q) ℝ
noncomputable def pl {D q} (X : Frame D q) (s : Fin q → Fin D) : ℝ := (X.submatrix s id).det
noncomputable def chart {D q} (p : (Fin q → Fin D) → ℝ) (s : Fin q → Fin D) : Frame D q := Matrix.of fun i k => p (Function.update s k i) / p s
noncomputable def proj {D q} (C : Frame D q) := C * (C.transpose * C)⁻¹ * C.transpose
noncomputable def frob {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) := Real.sqrt (∑ i, ∑ j, (M i j)^2)
theorem main : ∀ {D q : ℕ}, 0 < q → q ≤ D → ∀ X Y : Frame D q, X.transpose * X = 1 → Y.transpose * Y = 1 → ∀ s t, pl X s ≠ 0 → pl Y t ≠ 0 → frob (X * X.transpose - Y * Y.transpose) / Real.sqrt 2 = frob (proj (chart (pl X) s) - proj (chart (pl Y) t)) / Real.sqrt 2 := by sorry
end OMA.S_mo_365299
