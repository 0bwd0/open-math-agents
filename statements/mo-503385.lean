import Mathlib

/-! # On norms such that weak convergence and norm convergence imply strong convergence
https://mathoverflow.net/questions/503385
-/

namespace OMA.S_mo_503385
open Filter Topology

theorem main : ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [UniformConvexSpace X]
    (u : ℕ → X) (x : X),
    (∀ f : X →L[ℝ] ℝ, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) →
    Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖x‖) → Tendsto u atTop (𝓝 x) := by sorry

end OMA.S_mo_503385
