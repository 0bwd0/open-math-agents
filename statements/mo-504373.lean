import Mathlib
/-! # Dirichlet series giving powers of π at positive even integers
https://mathoverflow.net/questions/504373

Power-supported series: use frequency `m^k` with coefficient one (zero off the powers).
-/
namespace OMA.S_mo_504373
theorem main : ∀ k : ℕ, 0 < k → ∃ F : ℂ → ℂ, (∀ s : ℂ, 1 < s.re → HasSum (fun m : ℕ ↦ 1 / (((m+1 : ℕ)^k : ℕ) : ℂ)^s) (F s)) ∧ (∀ z, MeromorphicAt F z) ∧ ∀ n : ℕ, 0 < n → ∃ q : ℚ, F (2*n) = q * (Real.pi : ℂ)^(2*n*k) := by sorry
end OMA.S_mo_504373
