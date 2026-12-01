import Mathlib
/-! # Distance between radial points in flat space
In Euclidean space, corresponding t-fractional points on two straight
segments from the same base point are exactly t times as far apart as their
endpoints when t≥0. This verifies the flat case c(0,t)=t mentioned in the
question (in fact for every nonnegative t).
Source: https://mathoverflow.net/questions/284201
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_284201
theorem main : ∀ (n : ℕ) (p q r : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t →
  dist (p+t • (q-p)) (p+t • (r-p)) = t*dist q r := by sorry
end OMA.S_mo_284201