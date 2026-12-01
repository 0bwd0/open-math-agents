import Mathlib

/-! # Decomposition of an integral operator into a composition
https://mathoverflow.net/questions/88611
-/
namespace OMA.S_mo_88611
open MeasureTheory Set

theorem main : ∀ G : ℝ → ℝ → ℝ,
    (∀ (f : ℝ → ℝ), ContinuousOn f (Icc 0 1) → ∀ x ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun u => G x u * f u) volume 0 1) →
    ∃ L R : ℝ → ℝ → ℝ, ∀ (f : ℝ → ℝ), ContinuousOn f (Icc 0 1) →
      ∀ x ∈ Icc (0 : ℝ) 1,
        (∀ u ∈ Icc x 1, IntervalIntegrable (fun v => R u v * f v) volume 0 x) ∧
        IntervalIntegrable (fun u => L x u * ∫ v in 0..x, R u v * f v) volume x 1 ∧
        (∫ u in (0 : ℝ)..1, G x u * f u) =
          ∫ u in x..1, L x u * ∫ v in 0..x, R u v * f v := by sorry

end OMA.S_mo_88611
