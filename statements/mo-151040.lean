import Mathlib

/-! # Online estimation of covariance matrix
https://mathoverflow.net/questions/151040 -/
namespace OMA.S_mo_151040

/-- Batch average at time t, initialized with the first observation. -/
noncomputable def avg (a : ℝ) (t : ℕ) (f : ℕ → ℝ) : ℝ :=
  (1-a)^t * f 0 + ∑ k ∈ Finset.range t, a * (1-a)^(t-1-k) * f (k+1)

noncomputable def mean {n : ℕ} (a : ℝ) (x : ℕ → Fin n → ℝ) (t : ℕ) (i : Fin n) :=
  avg a t (fun k => x k i)

noncomputable def moment {n : ℕ} (a : ℝ) (x : ℕ → Fin n → ℝ) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => avg a t (fun k => x k i * x k j)

noncomputable def cov {n : ℕ} (a : ℝ) (x : ℕ → Fin n → ℝ) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => moment a x t i j - mean a x t i * mean a x t j

/-- Rank-one centered update; its computation does not subtract second moments. -/
def update {n : ℕ} (a : ℝ) (m y : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (1-a) * C i j + a * (1-a) * (y i - m i) * (y j - m j)

noncomputable def quad {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :=
  ∑ i, ∑ j, v i * C i j * v j

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ (a : ℝ), 0 < a → a ≤ 1 →
    ∀ (x : ℕ → Fin n → ℝ) (t : ℕ),
      (∀ i, mean a x (t+1) i = (1-a) * mean a x t i + a * x (t+1) i) ∧
      (∀ i j, moment a x (t+1) i j = (1-a) * moment a x t i j + a * x (t+1) i * x (t+1) j) ∧
      cov a x (t+1) = update a (mean a x t) (x (t+1)) (cov a x t) ∧
      (∀ v, 0 ≤ quad (cov a x t) v) := by sorry

end OMA.S_mo_151040
