import Mathlib

/-!
# Optimum frequency estimation over a Rayleigh fading channel
[Source](https://mathoverflow.net/questions/312372)
-/

namespace OMA.S_mo_312372

/-- The quadratic exponent `Z` from Eq. (4-12) for a complex fading amplitude `A`. -/
noncomputable def Z {N : ℕ} (rc : Fin N → ℂ) (Y : ℂ) (θ_c : ℝ) (A : ℂ) : ℝ :=
  (∑ k : Fin N, ‖rc k‖ ^ 2) - 2 * (Y * A * Complex.exp (-θ_c * Complex.I)).re +
    ∑ _k : Fin N, ‖A‖ ^ 2

/-- Averaging the conditional Gaussian likelihood `C₀ * exp(-(1/(2σ²)) * Z(A))` over a complex
fading amplitude `A = r * exp(i θ_A)` with Rayleigh-distributed magnitude `r` (scale `σ_A > 0`)
and uniformly distributed phase `θ_A ∈ (0, 2π)` yields `C₃ * exp((C₄ / (2σ²)) * ‖Y‖²)` with
explicit constants `C₃` and `C₄`. -/
theorem main :
    ∀ (N : ℕ) (rc : Fin N → ℂ) (Y : ℂ) (θ_c C₀ σ σ_A : ℝ),
      0 < σ → 0 < σ_A →
      ∫ r in Set.Ioi (0 : ℝ),
        (r / σ_A ^ 2 * Real.exp (-r ^ 2 / (2 * σ_A ^ 2))) *
          (∫ θ_A in Set.Ioo (0 : ℝ) (2 * Real.pi),
            (1 / (2 * Real.pi)) *
              (C₀ * Real.exp (-(1 / (2 * σ ^ 2)) *
                Z rc Y θ_c (r * Complex.exp (θ_A * Complex.I))))) =
        (C₀ * (σ ^ 2 / (N * σ_A ^ 2 + σ ^ 2)) *
          Real.exp (-(1 / (2 * σ ^ 2)) * ∑ k : Fin N, ‖rc k‖ ^ 2)) *
          Real.exp ((σ_A ^ 2 / (N * σ_A ^ 2 + σ ^ 2)) / (2 * σ ^ 2) * ‖Y‖ ^ 2) := by
  sorry

end OMA.S_mo_312372
