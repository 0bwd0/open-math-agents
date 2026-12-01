import Mathlib
/-! # Self-adjusting random walk
https://mathoverflow.net/questions/236296

There is no time-uniform second moment bound in terms of the two parameters alone,
even for two-point increment laws with both parameters fixed at one. `moment`
computes the second moment after n fresh independent draws, starting at x.
The positive-side increment is u or v; the negative-side law is its reflection.
-/
namespace OMA.S_mo_236296
noncomputable def moment (p u v : ℝ) : ℕ → ℝ → ℝ
  | 0, x => x^2
  | n+1, x => p * moment p u v n (if 0 ≤ x then x+u else x-u) +
    (1-p) * moment p u v n (if 0 ≤ x then x+v else x-v)
theorem main : ∀ C : ℝ, ∃ (p u v : ℝ) (n : ℕ), 0 < p ∧ p < 1 ∧
    p*u+(1-p)*v = -1 ∧ p*(u+1)^2+(1-p)*(v+1)^2 = 1 ∧ C < moment p u v n 0 := by sorry
end OMA.S_mo_236296
