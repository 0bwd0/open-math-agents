import Mathlib

namespace OMA.S_mo_77777

open Filter Topology Set

noncomputable def cdf (a b x : ℝ) : ℝ := 1 - (1 - x ^ a) ^ b

/-- Iterated Kumaraswamy distributions: fixed-point convergence for all shapes,
and power formulas for the two one-parameter subfamilies.
https://mathoverflow.net/questions/77777 -/
theorem main : ∀ (a b x : ℝ), 0 < a → 0 < b → x ∈ Icc 0 1 →
    (∃ L ∈ Icc (0 : ℝ) 1, cdf a b L = L ∧
      Tendsto (fun n : ℕ => (cdf a b)^[n] x) atTop (𝓝 L)) ∧
    (∀ n : ℕ, (a = 1 → (cdf a b)^[n] x = 1 - (1 - x) ^ (b ^ n)) ∧
       (b = 1 → (cdf a b)^[n] x = x ^ (a ^ n))) := by
  sorry

end OMA.S_mo_77777
