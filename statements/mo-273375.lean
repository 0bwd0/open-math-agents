import Mathlib
/-! # Another integral that has a closed form involving finite series of odd zeta values. Could it be reflexive?
https://mathoverflow.net/questions/273375
-/
namespace OMA.S_mo_273375
noncomputable def f (m : ℤ) : ℝ := ∫ x in (0:ℝ)..1, (Real.sinc (Real.pi*x/2)) ^ (-2*m)
/-- Iterated backward-signed forward difference. -/
def diff (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => a j
  | k+1, j => diff a k j - diff a k (j+1)
/-- Reflection by a convergent Newton series of negative moments. -/
theorem main : ∀ n : ℕ, 0 < n → HasSum (fun k => diff (fun j => f (-(n:ℤ)*j)) k 0) (f n) := by sorry
end OMA.S_mo_273375
