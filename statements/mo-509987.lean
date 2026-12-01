import Mathlib

/-!
# Sharp lower bounds for the Dedekind eta function as $y \to 0$ in the upper half-plane
[Source](https://mathoverflow.net/questions/509987)

We establish the sharp uniform lower bound for `‖ModularForm.eta z‖` as `z.im → 0⁺` in the
upper half-plane:
1. Uniformly for all `z : UpperHalfPlane` with `z.im ≤ 1`,
   `C * z.im ^ (-1/2) * Real.exp (-Real.pi / (12 * z.im)) ≤ ‖ModularForm.eta z‖`
   for a positive constant `C > 0` independent of `z.re`.
2. This bound is sharp along the imaginary axis `z = i y` as `y → 0⁺`, where
   `‖ModularForm.eta (I * y)‖ / (y ^ (-1/2) * Real.exp (-Real.pi / (12 * y))) → 1`.
-/

namespace OMA.S_mo_509987

theorem main :
    (∃ C : ℝ, 0 < C ∧ ∀ z : UpperHalfPlane, z.im ≤ 1 →
      C * z.im ^ (-(1 : ℝ) / 2) * Real.exp (-Real.pi / (12 * z.im)) ≤
        ‖ModularForm.eta z‖) ∧
    Filter.Tendsto
      (fun y : ℝ =>
        ‖ModularForm.eta (Complex.I * y)‖ /
          (y ^ (-(1 : ℝ) / 2) * Real.exp (-Real.pi / (12 * y))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  sorry

end OMA.S_mo_509987
