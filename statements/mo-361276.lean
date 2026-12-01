import Mathlib

/-! # Solutions of the differential equation f' = (f⁻¹)^[n]
https://mathoverflow.net/questions/361276

On the whole real line there are no solutions with a two-sided inverse.
-/
namespace OMA.S_mo_361276

theorem main : ∀ n : ℕ, 1 ≤ n → ¬ ∃ f : ℝ ≃ ℝ,
    ∀ x : ℝ, HasDerivAt (fun t => f t) (((fun t => f.symm t)^[n]) x) x := by sorry

end OMA.S_mo_361276
