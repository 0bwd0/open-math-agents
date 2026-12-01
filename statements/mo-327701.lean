import Mathlib
/-! # FDD convergence versus Skorohod convergence
https://mathoverflow.net/questions/327701
-/
namespace OMA.S_mo_327701
open Filter MeasureTheory Set Topology TopologicalSpace
open scoped NNReal
abbrev Path (E : Type) [MetricSpace E] := {x : ℝ≥0 → E // (∀ t, ContinuousWithinAt x (Ici t) t) ∧ ∀ t > 0, ∃ a, Tendsto x (𝓝[<] t) (𝓝 a)}
/-- Sequential characterization of J1: locally uniform approximation after increasing time changes. -/
def JConv {E : Type} [MetricSpace E] (y : ℕ → Path E) (x : Path E) : Prop :=
  ∃ l : ℕ → (ℝ≥0 ≃o ℝ≥0), ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ≤ T,
    dist (l n t) t < ε ∧ dist ((y n).1 (l n t)) (x.1 t) < ε
/-- J1 is metrizable, so its open sets are precisely its sequentially open sets. -/
def JOpen {E : Type} [MetricSpace E] (U : Set (Path E)) : Prop :=
  ∀ y x, JConv y x → x ∈ U → ∀ᶠ n in atTop, y n ∈ U
/-- Weak convergence in the open-set (Portmanteau) formulation. -/
theorem main : ∀ (Ω E : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [MetricSpace E] [CompleteSpace E] [LocallyCompactSpace E] [SeparableSpace E]
    (Y : ℕ → Ω → Path E) (X : Ω → Path E),
    (∀ U, JOpen U → (∀ n, MeasurableSet (Y n ⁻¹' U)) ∧ MeasurableSet (X ⁻¹' U)) →
    (∀ ω, Continuous (X ω).1) →
    (∀ k (t : Fin (k+1) → ℝ≥0), t 0 = 0 → StrictMono t →
      ∀ U : Set (Fin (k+1) → E), IsOpen U →
      (∀ n, MeasurableSet {ω | (fun i => (Y n ω).1 (t i)) ∈ U}) ∧
      MeasurableSet {ω | (fun i => (X ω).1 (t i)) ∈ U} ∧
      P {ω | (fun i => (X ω).1 (t i)) ∈ U} ≤ liminf (fun n => P {ω | (fun i => (Y n ω).1 (t i)) ∈ U}) atTop) →
    ∀ U, JOpen U → P (X ⁻¹' U) ≤ liminf (fun n => P (Y n ⁻¹' U)) atTop := by sorry
end OMA.S_mo_327701
