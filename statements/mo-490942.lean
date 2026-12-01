import Mathlib
/-! # Tonelli's theorem for Riemann integration
https://mathoverflow.net/questions/490942 -/
namespace OMA.S_mo_490942
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
abbrev I := Set.Icc (0 : ℝ) 1
/-- Tags for the equal partition into `n+1` intervals. -/
def Tags (n : ℕ) (t : Fin (n+1) → I) : Prop :=
  ∀ i, (i.val : ℝ) / (n+1) ≤ (t i : ℝ) ∧ (t i : ℝ) ≤ (i.val+1 : ℝ) / (n+1)
noncomputable def rs (f : I → ℝ≥0∞) (n : ℕ) (t : Fin (n+1) → I) :=
  ((n+1 : ℝ≥0∞)⁻¹) * ∑ i, f (t i)
/-- Tagged uniform-mesh characterization of the proper Riemann integral.
We record also its standard Lebesgue compatibility for Riemann integrable functions. -/
def HasRI (f : I → ℝ≥0∞) (a : ℝ≥0∞) : Prop :=
  a ≠ ⊤ ∧ AEMeasurable f volume ∧ (∫⁻ x, f x) = a ∧
  ∀ t : (n : ℕ) → Fin (n+1) → I, (∀ n, Tags n (t n)) →
    Tendsto (fun n => rs f n (t n)) atTop (𝓝 a)
theorem main : ∀ (f : I → I → ℝ≥0∞), (∀ x y, f x y ≠ ⊤) →
  ∀ (r c : I → ℝ≥0∞) (a b : ℝ≥0∞),
  (∀ x, HasRI (f x) (r x)) → (∀ y, HasRI (fun x => f x y) (c y)) →
  HasRI r a → HasRI c b → a = b := by sorry
end OMA.S_mo_490942
