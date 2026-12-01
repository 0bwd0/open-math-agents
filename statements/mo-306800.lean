import Mathlib

/-!
# The one-vector exterior-product volume
MathOverflow question 306800 asks for the volume of bounded tuples with bounded
exterior product. We compute its k = 1 case in every positive dimension n,
including the cutoff by both the ball radius r and the exterior bound B.

Source: https://mathoverflow.net/questions/306800
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_306800

theorem main : ∀ (n : ℕ), 0 < n → ∀ r B : ℝ,
    MeasureTheory.volume {x : EuclideanSpace ℝ (Fin n) | ‖x‖ < r ∧ ‖x‖ < B} =
      ENNReal.ofReal (min r B) ^ n *
        ENNReal.ofReal (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ)/2 + 1)) := by sorry

end OMA.S_mo_306800