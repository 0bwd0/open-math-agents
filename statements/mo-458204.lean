import Mathlib

/-!
# Lower & upper bound on the maximal component given the system of power sums
[Source](https://mathoverflow.net/questions/458204)
-/

namespace OMA.S_mo_458204

/-- The `k`-th power sum of a vector `x : Fin n → ℝ`. -/
noncomputable def powerSum {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, x i ^ k

/-- Closed-form lower bound on `max_i x_i` using `n` and the power sums `a 1, ..., a m`. -/
noncomputable def lowerBound (n : ℕ) (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m ≤ 1 then a 1 / (n : ℝ) else a m / a (m - 1)

/-- Closed-form upper bound on `max_i x_i` using the `m`-th power sum `a m`. -/
noncomputable def upperBound (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  (a m) ^ (1 / (m : ℝ))

theorem main :
    ∀ (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ), (∀ i, 0 < x i) →
      let a := powerSum x
      let M := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
      (∀ m : ℕ, 1 ≤ m → lowerBound n a m ≤ M ∧ M ≤ upperBound a m) ∧
      (∀ m₁ m₂ : ℕ, 1 ≤ m₁ → m₁ ≤ m₂ →
        lowerBound n a m₁ ≤ lowerBound n a m₂ ∧ upperBound a m₂ ≤ upperBound a m₁) ∧
      (Filter.Tendsto (fun m => lowerBound n a m) Filter.atTop (nhds M) ∧
       Filter.Tendsto (fun m => upperBound a m) Filter.atTop (nhds M)) := by
  sorry

end OMA.S_mo_458204
