import Mathlib

/-! # σ-fields as closure systems
https://mathoverflow.net/questions/338785

A sufficient condition: countably many binary observables with disjoint, nonempty
on-events and a common all-off outcome. For the empty meet the observables
must also generate the ambient field.
-/
namespace OMA.S_mo_338785
open MeasureTheory Set
noncomputable def field {Ω T : Type*} (X : T → Ω → ℝ) (S : Set T) : MeasurableSpace Ω :=
  ⨆ t : S, MeasurableSpace.comap (X t) (borel ℝ)

theorem main : ∀ (Ω T : Type*) [Countable T] (A : MeasurableSpace Ω)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : T → Ω → ℝ),
    (∀ t, Measurable (X t)) → (∀ t w, X t w = 0 ∨ X t w = 1) →
    (∀ i j w, X i w = 1 → X j w = 1 → i = j) →
    (∀ t, ∃ w, X t w = 1) → (∃ w, ∀ t, X t w = 0) → field X univ = A →
    (∀ S R, field X S ≤ field X R ↔ S ⊆ R) ∧
    (∀ C : Set (Set T), field X (sUnion C) = ⨆ S : C, field X S) ∧
    (∀ C : Set (Set T), field X (sInter C) = A ⊓ ⨅ S : C, field X S) ∧
    (∀ S R, field X (S ∩ R) = field X S ⊓ field X R) := by sorry
end OMA.S_mo_338785
