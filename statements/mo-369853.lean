import Mathlib
/-! # Are there differently normalized forms of the dual of the Turan-Kubilius inequality?
https://mathoverflow.net/questions/369853
-/
namespace OMA.S_mo_369853
open Finset Filter
noncomputable def avg (a : ℕ → ℂ) (x Q : ℕ) : ℝ :=
  (∑ p ∈ (Icc 1 Q).filter Nat.Prime, ‖((p : ℂ) / x) * (∑ n ∈ (Icc 1 x).filter (p ∣ ·), a n) - (1 / (x : ℂ)) * ∑ n ∈ Icc 1 x, a n‖) / Q
noncomputable def rate (Q : ℕ) : ℝ := 2 * (((Icc 1 Q).filter Nat.Prime).card : ℝ) / Q
theorem main : (∀ (a : ℕ → ℂ), (∀ n, ‖a n‖ ≤ 1) → ∀ x Q : ℕ, 0 < x → 0 < Q → avg a x Q ≤ rate Q) ∧ Tendsto rate atTop (nhds 0) := by sorry
end OMA.S_mo_369853
