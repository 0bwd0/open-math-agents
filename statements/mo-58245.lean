import Mathlib

/-! # Relative convergence of probability measures
https://mathoverflow.net/questions/58245 -/
namespace OMA.S_mo_58245
open MeasureTheory Filter Set Topology

noncomputable def mass {α : Type*} [MeasurableSpace α] (p : ProbabilityMeasure α) (s : Set α) : ℝ := p.toMeasure.real s

def Relative {α : Type*} [MeasurableSpace α] (p : ℕ → ProbabilityMeasure α) (q : ProbabilityMeasure α) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s, MeasurableSet s → |mass (p n) s - mass q s| ≤ ε * mass q s

structure RV (α : Type*) [MeasurableSpace α] where
  prob : ProbabilityMeasure α
  value : α → ℝ
  meas : Measurable value

noncomputable def law {α : Type*} [MeasurableSpace α] (X : RV α) : ProbabilityMeasure ℝ := X.prob.map X.meas.aemeasurable

def LawConv {α : Type*} [MeasurableSpace α] (X : ℕ → RV α) (Y : RV α) : Prop := Relative (fun n => law (X n)) (law Y)

noncomputable def G (p : ProbabilityMeasure ℝ) : ℝ := by
  classical
  exact if ∃ x : ℝ, mass p ({x}ᶜ) = 0 then 1 else 0

theorem main :
    (∀ (p : ℕ → ProbabilityMeasure Bool) (q : ProbabilityMeasure Bool),
      (0 < mass q {true} → mass q {true} < 1 → Tendsto (fun n => mass (p n) {true}) atTop (𝓝 (mass q {true})) → Relative p q) ∧
      (mass q {true} = 0 → (∀ n, 0 < mass (p n) {true}) → ¬ Relative p q)) ∧
    (∀ {α : Type*} [MeasurableSpace α] (p : ℕ → ProbabilityMeasure α) (q : ProbabilityMeasure α) (f : α → ℝ) (hf : Measurable f), Relative p q → LawConv (fun n => ⟨p n, f, hf⟩) ⟨q, f, hf⟩) ∧
    (∀ {α : Type*} [MeasurableSpace α] (X : ℕ → RV α) (Y : RV α), LawConv X Y → Tendsto (fun n => G (law (X n))) atTop (𝓝 (G (law Y)))) := by sorry
end OMA.S_mo_58245
