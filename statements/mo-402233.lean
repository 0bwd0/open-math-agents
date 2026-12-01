import Mathlib
/-! # Alternate series representation for the golden-ratio fibonorial exponential
https://mathoverflow.net/questions/402233
-/
namespace OMA.S_mo_402233
-- F_j = Nat.fib (j+1); multiply F_1 through F_k.
def fac : ℕ → ℝ
| 0 => 1
| k+1 => fac k * (Nat.fib (k+2) : ℝ)

noncomputable def E (z : ℝ) := ∑' k : ℕ, z^k / fac k

/-- A dilation formula representing the requested sum by two series at smaller arguments. -/
theorem main : (∀ z : ℝ, Summable (fun k : ℕ => z^k / fac k)) ∧
 ∀ x : ℝ, let p := Real.goldenRatio; let q := Real.goldenConj; let t := p^x / p
 (∑' k : ℕ, p^(x*k) / fac k) = 1 + (Real.sqrt 5 * t * E t + q * (E (q*t) - 1)) / p := by sorry
end OMA.S_mo_402233
