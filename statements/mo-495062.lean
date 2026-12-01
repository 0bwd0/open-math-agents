import Mathlib

/-!
# $L^p$-norms of Hermite polynomials with variance different from 1
[Source](https://mathoverflow.net/questions/495062)
-/

namespace OMA.S_mo_495062

theorem main :
    ∀ σ : ℝ, 1 < σ → ∃ K : ℝ, ∀ n : ℕ,
      ∫ x : ℝ, |Polynomial.aeval (σ * x) (Polynomial.hermite n)| ^ (2 / σ ^ 2)
        ∂(ProbabilityTheory.gaussianReal 0 1) ≤ K * (Nat.factorial n : ℝ) := by
  sorry

end OMA.S_mo_495062
