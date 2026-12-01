import Mathlib
/-! # Maximizing the sum of a decreasing function over a separated set
https://mathoverflow.net/questions/252660 -/
namespace OMA.S_mo_252660
open scoped ENNReal BigOperators
open Set
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
theorem main : ∀ (n : ℕ) (_ : 0 < n) (d : ℝ), 0 < d → ∀ (f : ℝ → ℝ),
    (∀ r ≥ 0, 0 < f r) → AntitoneOn f (Ici d) → ∀ S : Set (E n),
    0 ∈ S → S.Pairwise (fun x y => d ≤ dist x y) →
    (∑' x : S, ENNReal.ofReal (f ‖(x : E n)‖)) ≤
      ∑' k : ℕ, ENNReal.ofReal (((2 * (k : ℝ) + 3)^n) * f ((k : ℝ) * d)) := by sorry
end OMA.S_mo_252660
