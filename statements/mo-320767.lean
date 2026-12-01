import Mathlib
/-! # How sensitive are Neural Networks to weight change?
https://mathoverflow.net/questions/320767

Non-identifiability of the expected displacement: already for a width-two ReLU network with scalar readout there are two centered fair-coin noise laws of the prescribed radius giving different means. -/
namespace OMA.S_mo_320767
open scoped Matrix.Norms.Frobenius
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev Vec := Fin 2 → ℝ
def output (B W : Mat) (r x : Vec) : ℝ :=
  let h := fun i => max 0 ((B.mulVec x) i)
  ∑ j, r j * max 0 ((W.mulVec h) j)
noncomputable def meanChange (B W : Mat) (r x : Vec) (E : Mat) : ℝ :=
  (|output B (W + E) r x - output B W r x| + |output B (W - E) r x - output B W r x|) / 2

theorem main : ∃ (B W E D : Mat) (r x : Vec) (M : ℝ),
  0 < ‖W‖ ∧ x ≠ 0 ∧ ‖B‖ ≤ M ∧ ‖W‖ ≤ M ∧ (∑ i, |r i|) ≤ M ∧
  ‖W + E‖ ≤ M ∧ ‖W - E‖ ≤ M ∧ ‖W + D‖ ≤ M ∧ ‖W - D‖ ≤ M ∧
  ‖E‖ = ‖W‖ / 10 ∧ ‖D‖ = ‖W‖ / 10 ∧ meanChange B W r x E ≠ meanChange B W r x D := by sorry
end OMA.S_mo_320767
