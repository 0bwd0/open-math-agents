import Mathlib

/-!
# Distinguishing signals with same frequency but different phase
[Source](https://mathoverflow.net/questions/250669)
-/

namespace OMA.S_mo_250669

noncomputable def signal (n : ℕ) (ω : ℝ) (θ : Fin n → ℝ) (a : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, a i * Real.cos (ω * t + θ i)

theorem main :
    ∀ (n : ℕ), 3 ≤ n → ∀ (ω : ℝ) (θ : Fin n → ℝ),
      ¬ Function.Injective (signal n ω θ) := by
  sorry

end OMA.S_mo_250669
