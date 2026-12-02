import Mathlib

/-!
# Large deviations under simultaneous subset constraints

Source: TLeble (Thomas Leblé), https://mathoverflow.net/questions/208736
(CC BY-SA 3.0). The author's comment specifies the uniform cube conditioned
on the joint event. The exact support and the probability lower bound apply
to arbitrary positive cardinality-dependent constraint profiles.
Formalization: @thomasharvey94.
-/

namespace OMA.S_mo_208736
open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal
abbrev V (n : ℕ) := Fin n → ℝ
def feasible (n k₀ : ℕ) (f : ℕ → ℝ) : Set (V n) :=
  {x | x ∈ Set.univ.pi (fun _ => Set.Icc (-1) 1) ∧
    ∀ s : Finset (Fin n), k₀ ≤ s.card → |∑ i ∈ s, x i| ≤ f s.card}
noncomputable def iid (n : ℕ) : Measure (V n) :=
  Measure.pi fun _ : Fin n => cond (volume : Measure ℝ) (Icc (-1) 1)
noncomputable def coordinateBound (n k₀ : ℕ) (f : ℕ → ℝ) : ℝ :=
  (insert (1 : ℝ) ((Finset.Icc k₀ n).image fun k => f k / (k : ℝ))).min' (insert_nonempty _ _)
noncomputable def total (n : ℕ) : V n →ₗ[ℝ] ℝ := ∑ i : Fin n, LinearMap.proj i
noncomputable def tail (n k₀ : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℝ :=
  (cond (iid n) (feasible n k₀ f)).real {x | t * ((n : ℝ) * coordinateBound n k₀ f) ≤ total n x}

theorem main : (∀ (n k₀ : ℕ) (f : ℕ → ℝ), 0 < n → 0 < k₀ → (∀ k, k₀ ≤ k → k ≤ n → 0 < f k) →
      IsGreatest (total n '' feasible n k₀ f) ((n : ℝ) * coordinateBound n k₀ f) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) ^ n / 2 ≤ tail n k₀ f t) ∧
    (∀ (k₀ : ℕ → ℕ) (f : ℕ → ℕ → ℝ) (t : ℕ → ℝ), (∀ n, 0 < k₀ n) →
      (∀ n k, k₀ n ≤ k → k ≤ n → 0 < f n k) → (∀ n, 0 ≤ t n) → Tendsto t atTop (𝓝 0) →
      Tendsto (fun n : ℕ => Real.log (tail n (k₀ n) (f n) (t n)) / (n : ℝ)) atTop (𝓝 0)) ∧
    ∀ (n k₀ : ℕ), 0 < k₀ → k₀ ≤ n → ∀ a C : ℝ, 0 ≤ a → 0 ≤ C →
      coordinateBound n k₀ (fun k => C * (k : ℝ) ^ (1 - a)) = min 1 (C * (n : ℝ) ^ (-a)) := by
  sorry

end OMA.S_mo_208736
