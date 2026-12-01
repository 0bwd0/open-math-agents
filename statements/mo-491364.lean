import Mathlib

/-!
# Uniqueness of the Schwarzian Derivative
[Source](https://mathoverflow.net/questions/491364)
-/

namespace OMA.S_mo_491364

noncomputable def schwarzian (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (fun w => deriv (deriv f) w / deriv f w) z -
    (1 / 2 : ℂ) * (deriv (deriv f) z / deriv f z) ^ 2

theorem main :
    ∀ S : (ℂ → ℂ) → (ℂ → ℂ),
      (∀ (f : ℂ → ℂ) (U : Set ℂ), IsOpen U → AnalyticOnNhd ℂ f U → (∀ z ∈ U, deriv f z ≠ 0) →
        AnalyticOnNhd ℂ (S f) U) →
      (∀ (f l : ℂ → ℂ) (U V : Set ℂ),
        IsOpen U → IsOpen V →
        AnalyticOnNhd ℂ f V → (∀ z ∈ V, deriv f z ≠ 0) →
        AnalyticOnNhd ℂ l U → (∀ z ∈ U, deriv l z ≠ 0) →
        Set.MapsTo l U V →
        ∀ z ∈ U, S (f ∘ l) z = (deriv l z) ^ 2 * S f (l z) + S l z) →
      ∃ c : ℂ, ∀ (f : ℂ → ℂ) (U : Set ℂ),
        IsOpen U → AnalyticOnNhd ℂ f U → (∀ z ∈ U, deriv f z ≠ 0) →
        ∀ z ∈ U, S f z = c * schwarzian f z := by
  sorry

end OMA.S_mo_491364
