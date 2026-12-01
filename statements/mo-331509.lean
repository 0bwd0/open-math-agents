import Mathlib

/-!
# Projection of a function $f\in L^1(\Omega)$ onto a finite dimensional subspace
[Source](https://mathoverflow.net/questions/331509)
-/

namespace OMA.S_mo_331509

open MeasureTheory

theorem main :
    ∀ (n k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (_hΩ_open : IsOpen Ω) (_hΩ_conn : IsConnected Ω) (_hΩ_fin : volume Ω < ⊤)
      (f : EuclideanSpace ℝ (Fin n) → ℝ) (_hf : IntegrableOn f Ω volume)
      (gs : Fin k → (EuclideanSpace ℝ (Fin n) → ℝ))
      (_hgs : ∀ i, IntegrableOn (gs i) Ω volume),
      let Y := Submodule.span ℝ (Set.range gs)
      ∀ g ∈ Y,
        (∫ x in Ω, |f x - g x| =
            sInf ((fun h => ∫ x in Ω, |f x - h x|) '' (Y : Set (EuclideanSpace ℝ (Fin n) → ℝ)))) ↔
          ∀ h ∈ Y,
            |∫ x in Ω, Real.sign (f x - g x) * h x| ≤ ∫ x in {x ∈ Ω | f x = g x}, |h x| := by
  sorry

end OMA.S_mo_331509
