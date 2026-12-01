import Mathlib

/-!
# Comparison of concentrations of different $L^p$-norms of (sub) Gaussian distributions
[Source](https://mathoverflow.net/questions/357089)
-/

namespace OMA.S_mo_357089

open MeasureTheory ProbabilityTheory

noncomputable def lpNorm (p : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, |x i| ^ p) ^ (1 / p)

theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (p q : ℝ), 1 ≤ q → q ≤ p →
    ∀ (t : ℝ), 0 < t →
      let μ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
      μ {x | |lpNorm p x - ∫ y, lpNorm p y ∂μ| > t} ≤
        μ {x | |lpNorm q x - ∫ y, lpNorm q y ∂μ| > t} := by
  sorry

end OMA.S_mo_357089
