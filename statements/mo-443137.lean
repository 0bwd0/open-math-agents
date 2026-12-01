import Mathlib
/-! # On fractional parts and Behrend’s construction
https://mathoverflow.net/questions/443137 -/
namespace OMA.S_mo_443137
/-- Coordinates of θ are arbitrary real lifts. -/
def close {D : ℕ} (θ : Fin D → ℝ) (n : ℕ) (r : ℝ) : Prop :=
  ∃ z : Fin D → ℤ, ∀ i, |n * θ i - z i| < r
noncomputable def hits {D : ℕ} (θ : Fin D → ℝ) (N : ℕ) : Finset ℕ := by
  classical exact (Finset.Icc 1 N).filter (fun n => close θ n (1/4))
noncomputable def delta {D : ℕ} (θ : Fin D → ℝ) (N : ℕ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ n ∈ Finset.Icc 1 N, close θ n r}
noncomputable def sigmaD (D N : ℕ) : ℝ :=
  sSup (Set.range (fun θ : Fin D → ℝ => Real.sqrt (delta θ N) * (hits θ N).card))
noncomputable def sigma (N : ℕ) : ℝ :=
  sSup (Set.range (fun d : ℕ => sigmaD (d+1) N / (d+1 : ℕ)))
/-- Tunable packing bounds, with a dimension cutoff for the normalized supremum. -/
theorem main : ∀ N k : ℕ, 1 ≤ N → 1 ≤ k →
  (∀ D : ℕ, 1 ≤ D → sigmaD D N ≤ max ((k^D : ℕ)/2 : ℝ) (N * Real.sqrt (1/(2*k)))) ∧
  (∀ d : ℕ, sigma N ≤ max (max ((k^d : ℕ)/2 : ℝ) (N * Real.sqrt (1/(2*k)))) (N / (2 * (d+1 : ℝ)))) := by sorry
end OMA.S_mo_443137
