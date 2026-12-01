import Mathlib
open InnerProductSpace

namespace OMA.S_mo_393725

/-- For points on a unit sphere, squared chordal distance is
`4 sin²(θ/2)` when the spherical angle is `θ`. This gives the intrinsic
kernel `1/(4 sin²(θ/2))` for the spherical version of the cross energy in
MathOverflow 393725. The Möbius invariance and double integration are not
formalized here.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) (θ : ℝ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℝ = Real.cos θ),
    dist x y ^ 2 = 4 * (Real.sin (θ/2))^2 ∧
      1 / dist x y ^ 2 = 1 / (4 * (Real.sin (θ/2))^2) := by
  sorry

end OMA.S_mo_393725
