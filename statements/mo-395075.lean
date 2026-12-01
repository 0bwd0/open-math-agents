import Mathlib

/-!
# Squared Schatten norms under a spatial partition

Source: https://mathoverflow.net/questions/395075
Credit: @IvanWest33
-/

namespace OMA.S_mo_395075

open MeasureTheory
open scoped ENNReal

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
noncomputable abbrev H (d : ℕ) := Lp ℂ 2 (volume : Measure (Space d))
abbrev Op (d : ℕ) := H d →L[ℂ] H d

/-- The singular value with zero-based index n, given by the operator-norm
distance to the maps of rank at most n. For compact Hilbert-space operators
these approximation numbers are the usual singular values. -/
noncomputable def singular {d : ℕ} (A : Op d) (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ F : Op d, FiniteDimensional ℂ (LinearMap.range F.toLinearMap) ∧
    Module.finrank ℂ (LinearMap.range F.toLinearMap) ≤ n ∧ r = ‖A - F‖}

/-- The extended Schatten p-norm. Finiteness at p = 2 means Hilbert-Schmidt. -/
noncomputable def schatten {d : ℕ} (p : ℝ) (A : Op d) : ℝ≥0∞ :=
  (∑' n : ℕ, (ENNReal.ofReal (singular A n)) ^ p) ^ (1 / p)

/-- B is the part of A supported on Ω. Thus A - B is its complementary
part. The pointwise identification is almost everywhere on L². -/
theorem main : ∀ (d : ℕ) (A B : Op d) (Ω : Set (Space d)), MeasurableSet Ω →
    schatten 2 A < ⊤ →
    (∀ f : H d, (⇑(B f) : Space d → ℂ) =ᵐ[volume] Ω.indicator (⇑(A f))) →
    ∀ p : ℝ, 2 < p →
    schatten p A ^ (2 : ℕ) ≤ schatten p B ^ (2 : ℕ) + schatten p (A - B) ^ (2 : ℕ) := by
  sorry

end OMA.S_mo_395075
