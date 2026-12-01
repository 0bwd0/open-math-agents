import Mathlib
/-! # An upper bound for the growth of a Galton-Watson tree with binomial offspring distribution
https://mathoverflow.net/questions/180160
-/
namespace OMA.S_mo_180160
open MeasureTheory
/-- An edge is labelled by the sequence of child indices leading to its endpoint. -/
def edgeLabel {n i : ℕ} (v : Fin i → Fin n) (j : Fin i) : List (Fin n) :=
  (List.ofFn v).take (j.val + 1)
def path {n i : ℕ} (v : Fin i → Fin n) := Finset.univ.image (edgeLabel v)
def alive {Ω : Type*} {n i : ℕ} (edge : List (Fin n) → Set Ω) (v : Fin i → Fin n) : Set Ω :=
  ⋂ l ∈ path v, edge l
noncomputable def generation {Ω : Type*} {n : ℕ} (edge : List (Fin n) → Set Ω) (i : ℕ) (ω : Ω) : ℝ :=
  ∑ v : Fin i → Fin n, (alive edge v).indicator (fun _ => (1 : ℝ)) ω
/-- Independent Bernoulli(p) edges in the full n-ary tree give binomial offspring. -/
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (n : ℕ) (p : Set.Icc (0 : ℝ) 1) (edge : List (Fin n) → Set Ω),
  (∀ l, MeasurableSet (edge l)) →
  (∀ s : Finset (List (Fin n)), [] ∉ s → μ.real (⋂ l ∈ s, edge l) = p.val ^ s.card) →
  ∀ (i : ℕ) (c : ℝ), 1 < c →
  μ.real {ω | c * ((n : ℝ) * p.val)^i < generation edge i ω} ≤ 1 / c := by sorry
end OMA.S_mo_180160
