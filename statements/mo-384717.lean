import Mathlib
/-! # Properness of real analytic maps?
https://mathoverflow.net/questions/384717

A sufficient homogeneous-coefficient test for a globally convergent expansion:
a uniformly positive quadratic part and nonnegative remaining diagonal forms.
-/
namespace OMA.S_mo_384717
abbrev E (n : ℕ) := Fin n → ℝ
theorem main : ∀ (n : ℕ), 0 < n → ∀ (f : E n → ℝ)
    (p : FormalMultilinearSeries ℝ (E n) ℝ), AnalyticOnNhd ℝ f Set.univ →
    (∀ x, HasSum (fun k => p k (fun _ => x)) (f x)) →
    (∃ c : ℝ, 0 < c ∧ ∀ x : E n, c * ‖x‖ ^ 2 ≤ p 2 (fun _ => x)) →
    (∀ k : ℕ, k ≠ 2 → ∀ x : E n, 0 ≤ p k (fun _ => x)) → IsProperMap f := by sorry
end OMA.S_mo_384717
