import Mathlib
/-! # Existence of optimal control
https://mathoverflow.net/questions/203109 -/
namespace OMA.S_mo_203109
open MeasureTheory Set
abbrev V (d : ℕ) := Fin d → ℝ
def Feasible {d m : ℕ} (T : ℝ) (a b : V d) (U : Set (V m)) (f : V d × V m → V d) (x : ℝ → V d) (u : ℝ → V m) : Prop :=
  Measurable (fun t : Icc 0 T => u t) ∧ (∀ t ∈ Icc 0 T, u t ∈ U) ∧ AbsolutelyContinuousOnInterval x 0 T ∧ x 0 = a ∧ x T = b ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt x (f (x t, u t)) t
noncomputable def cost {d m : ℕ} (T : ℝ) (c : V d × V m → ℝ) (x : ℝ → V d) (u : ℝ → V m) := ∫ t in (0:ℝ)..T, c (x t, u t)
theorem main : ∀ (d m : ℕ), 0 < d → 0 < m → ∀ (T : ℝ), 0 < T → ∀ (a b : V d) (U : Set (V m)), IsCompact U → ∀ (f : V d × V m → V d), ContDiff ℝ 1 f → ∀ (c : V d × V m → ℝ), (∃ M : ℝ, ∀ z, |c z| ≤ M) → LowerSemicontinuous c → (∃ x u, Feasible T a b U f x u) → ∃ x u, Feasible T a b U f x u ∧ ∀ y v, Feasible T a b U f y v → cost T c x u ≤ cost T c y v := by sorry
end OMA.S_mo_203109
