import Mathlib
/-! # Recovering full regularity by energy method in the heat equation
https://mathoverflow.net/questions/103541 -/
namespace OMA.S_mo_103541
open MeasureTheory Set
/-- Positive real Fourier modes, for either the sine or the cosine coefficients. -/
def band (j : ℕ) := Finset.Ico (2^j) (2^(j+1))
noncomputable def energy (v : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) := ∑ n ∈ band j, v n t ^ 2
/-- Dyadic squared Sobolev norm, truncated after finitely many shells. -/
noncomputable def sob (w : ℝ) (v : ℕ → ℝ → ℝ) (J : ℕ) (t : ℝ) := ∑ j ∈ Finset.range J, w^j * energy v j t
/-- The weight w = 2^(2s) ranges over all w > 1 for s > 0. The zero frequency is included separately. -/
theorem main : ∀ (T w : ℝ) (u f : ℕ → ℝ → ℝ), 0 < T → 1 < w →
 (∀ n, AbsolutelyContinuousOnInterval (u n) 0 T) →
 (∀ᵐ t ∂volume, t ∈ Icc 0 T → ∀ n, HasDerivAt (u n) (- (n:ℝ)^2 * u n t + f n t) t) →
 (∃ A : ℝ, ∀ J, sob 16 u J 0 ≤ A) →
 (∃ B : ℝ, ∀ᵐ t ∂volume, t ∈ Icc 0 T → ∀ J, sob w f J t ≤ B) →
 ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ J, u 0 t ^ 2 + sob 16 u J t ≤ C := by sorry
end OMA.S_mo_103541
