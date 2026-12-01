import Mathlib

/-! # Real matrices with complex eigenvalues of bounded modulus
https://mathoverflow.net/questions/338869
-/
namespace OMA.S_mo_338869

open MeasureTheory

noncomputable def circleVec (t : ℝ) : Fin 2 → ℝ := ![Real.cos t, Real.sin t]

noncomputable def lengthSq (v : Fin 2 → ℝ) : ℝ := v 0 ^ 2 + v 1 ^ 2

/-- Even on the circle, the fraction that stays in any prescribed ball can be arbitrarily small. -/
theorem main : ∀ ε R : ℝ, 0 < ε → 0 < R → ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
    (∀ z : ℂ, (A.charpoly.map Complex.ofRealHom).IsRoot z → z.im ≠ 0 ∧ ‖z‖ < 1) ∧
    volume {t : ℝ | t ∈ Set.Icc 0 (2 * Real.pi) ∧ lengthSq (A.mulVec (circleVec t)) ≤ R ^ 2} <
      ENNReal.ofReal (ε * (2 * Real.pi)) := by sorry

end OMA.S_mo_338869
