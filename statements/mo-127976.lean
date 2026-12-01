import Mathlib

/-!
# The maximum in the Poisson problem on the cube with constant source
[Source](https://mathoverflow.net/questions/127976)

For any dimension `n ≥ 1`, any classical solution `u ∈ C([0,1]^n) ∩ C²((0,1)^n)` of the
Dirichlet Poisson problem `-Δu = 1` in `(0,1)^n` with `u = 0` on `∂(0,1)^n` satisfies
the explicit `O(1 / log n)` (hence `o(1)` as `n → ∞`) upper bound
`u x ≤ 1 / (2 * log (2 * n))` for all `x ∈ [0,1]^n`, and in particular at the center
`x₀ = (1/2, ..., 1/2)`.
-/

namespace OMA.S_mo_127976

/-- The open unit cube `(0, 1)^n`. -/
def openCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, 0 < x i ∧ x i < 1}

/-- The closed unit cube `[0, 1]^n`. -/
def closedCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- The Euclidean Laplacian `Δu(x) = ∑ᵢ ∂²u/∂xᵢ²(x)`. -/
noncomputable def laplacian {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, deriv (deriv (fun t : ℝ => u (Function.update x i t))) (x i)

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (u : (Fin n → ℝ) → ℝ),
      ContinuousOn u (closedCube n) →
      ContDiffOn ℝ 2 u (openCube n) →
      (∀ x ∈ openCube n, -laplacian u x = 1) →
      (∀ x ∈ closedCube n \ openCube n, u x = 0) →
      ∀ x ∈ closedCube n, u x ≤ 1 / (2 * Real.log (2 * n)) := by
  sorry

end OMA.S_mo_127976
