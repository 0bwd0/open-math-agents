import Mathlib

/-!
# A difficult integral which the Risch algorithm shows is not elementary
[Source](https://mathoverflow.net/questions/195585)
-/

namespace OMA.S_mo_195585

theorem main : ∀ (a δ : ℝ), 0 < a → 0 < δ → δ < 1 →
    HasSum
      (fun n : ℕ =>
        -((1 + (-1 : ℝ) ^ (n + 1) * a) * (1 - δ ^ (n + 1) + (1 - δ) ^ (n + 1)) *
          (Real.log a) ^ (n + 1)) / ((n + 1 : ℝ) * ((n + 1).factorial : ℝ)))
      (∫ x in δ..1, (a ^ x - 1) * (a ^ (1 - x) - 1) / (x * (1 - x))) := by
  sorry

end OMA.S_mo_195585
