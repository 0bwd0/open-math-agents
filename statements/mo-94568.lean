import Mathlib

/-!
https://mathoverflow.net/questions/94568

Bound the integral uniformly in the spatial translation and the real energy as the
positive imaginary part tends to zero. Write the dimension as n+2 and identify the
last two real coordinates with the complex plane, using product Lebesgue measure.
The squared Euclidean length is the sum of the squared lengths of the two components.
The square root is the modulus of the complex denominator. The common constants C
and δ express the two suprema and the small-parameter bound.
The MathOverflow question has no posted answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_94568

open Real MeasureTheory

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Space (n : ℕ) := V n × ℂ

noncomputable abbrev spaceVolume (n : ℕ) : Measure (Space n) :=
  (volume : Measure (V n)).prod (volume : Measure ℂ)

noncomputable def lengthSq {n : ℕ} (w : Space n) : ℝ := ‖w.1‖^2 + ‖w.2‖^2

noncomputable def kernel {n : ℕ} (ε α : ℝ) (z w : Space n) : ℝ :=
  (sqrt ((α - lengthSq w)^2 + ε^2))⁻¹ * ((1 + lengthSq (w-z))^(n+2))⁻¹

theorem main : ∀ n : ℕ, ∃ C > 0, ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ δ →
    ∀ (α : ℝ) (z : Space n), Integrable (kernel ε α z) (spaceVolume n) ∧ (∫ w, kernel ε α z w ∂spaceVolume n) ≤ C * |log ε| := by
  sorry

end OMA.S_mo_94568
