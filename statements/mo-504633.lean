import Mathlib

/-! # Fatten K, how much does it grow? Large-radius volume asymptotics
https://mathoverflow.net/questions/504633
-/
namespace OMA.S_mo_504633
open Set Filter MeasureTheory Metric
open scoped Pointwise Topology

theorem main : ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin (n+1)))),
    IsCompact K → Convex ℝ K → (interior K).Nonempty →
    Tendsto (fun r : ℝ => ((volume.real (K + closedBall 0 r)) - volume.real K) / r^(n+1))
      atTop (𝓝 (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1))) := by sorry
end OMA.S_mo_504633
