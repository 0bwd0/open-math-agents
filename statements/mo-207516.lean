import Mathlib
/-! # Concavity of mixed volumes and mixed discriminants
https://mathoverflow.net/questions/207516

We test joint concavity already for two distinct slots in dimension two.
In this dimension polarization at unit coefficients extracts the mixed term.
-/
namespace OMA.S_mo_207516
open scoped Pointwise
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
noncomputable def disc (A B : Mat) : ℝ := ((A+B).det - A.det - B.det)/2
noncomputable def mix (t : ℝ) (A B : Mat) := t • A + (1-t) • B
abbrev Plane := ℝ × ℝ
def Body (K : Set Plane) := IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty
noncomputable def area (K : Set Plane) := MeasureTheory.volume.real K
noncomputable def mixedArea (K L : Set Plane) := (area (K+L) - area K - area L)/2
noncomputable def interp (t : ℝ) (K L : Set Plane) := t • K + (1-t) • L

theorem main : (∃ A A' B B' : Mat, A.PosDef ∧ A'.PosDef ∧ B.PosDef ∧ B'.PosDef ∧
    ¬ ConcaveOn ℝ (Set.Icc 0 1) (fun t => Real.sqrt (disc (mix t A A') (mix t B B')))) ∧
    (∃ K K' L L' : Set Plane, Body K ∧ Body K' ∧ Body L ∧ Body L' ∧
    ¬ ConcaveOn ℝ (Set.Icc 0 1) (fun t => Real.sqrt (mixedArea (interp t K K') (interp t L L')))) := by sorry
end OMA.S_mo_207516
