import Mathlib

/-!
# Does the following inequality hold under Zygmund condition?
[Source](https://mathoverflow.net/questions/162982)
-/

namespace OMA.S_mo_162982

theorem main :
    ∀ (α : ℝ) (f f' : ℝ → ℝ),
      (1 / 2 : ℝ) < α →
      Continuous f →
      (∃ C : ℝ, ∀ x δ : ℝ, |δ| < 1 →
        |f (x + δ) + f (x - δ) - 2 * f x| ≤ C * (|δ| / (Real.log (1 / |δ|)) ^ α)) →
      (∀ u v : ℝ, IntervalIntegrable f' MeasureTheory.volume u v ∧
        (∫ y in u..v, f' y) = f v - f u) →
      (∃ C' : ℝ, ∀ a c : ℝ, a < c → c - a < 1 →
        (∫ x in a..c,
          |(∫ y in a..x, f' y * (y - a) / (x - a) ^ 2) -
            (∫ y in x..c, f' y * (c - y) / (c - x) ^ 2)|) ≤
          C' * ((c - a) / (Real.log (1 / (c - a))) ^ α)) := by
  sorry

end OMA.S_mo_162982
