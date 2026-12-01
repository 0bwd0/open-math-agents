import Mathlib
/-! # Uniform sub-linearity of sub-additive functions on groups
https://mathoverflow.net/questions/211438

A family for questions 2 and 3: all virtually cyclic groups, with only finitely supported laws tested. The finite set R supplies representatives for the right cosets of a cyclic subgroup.
-/
namespace OMA.S_mo_211438
open MeasureTheory Filter

def walk {G : Type*} [Group G] (x : ℕ → G) : ℕ → G
  | 0 => 1
  | n+1 => x n * walk x n

theorem main : ∀ (G : Type*) [Group G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (S : Finset G), (∀ g : G, ∃ w : List G, (∀ s ∈ w, s ∈ S) ∧ w.prod = g) →
    (∃ (a : G) (R : Finset G), ∀ g : G, ∃ r ∈ R, ∃ k : ℤ, g = a ^ k * r) →
    ∀ f : G → ℝ, (∀ g h, f (g*h) ≤ f g + f h) →
    (∀ (μ : Measure G) [IsProbabilityMeasure μ], (∃ T : Finset G, μ ((T : Set G)ᶜ) = 0) →
      ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => μ), Tendsto (fun n : ℕ => f (walk x n) / n) atTop (nhds 0)) →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ w : List G, (∀ s ∈ w, s ∈ S) → N ≤ w.length → f w.prod ≤ w.length * ε := by sorry
end OMA.S_mo_211438
