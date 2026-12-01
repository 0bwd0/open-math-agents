import Mathlib

/-! # How are the infinity norm of Fourier transforms of sign vectors distributed?
https://mathoverflow.net/questions/208877
-/
namespace OMA.S_mo_208877

def sign (b : Bool) : ℂ := if b then 1 else -1

noncomputable def evalSign {n : ℕ} (x : Fin n → Bool) (z : ℂ) : ℂ :=
  ∑ j, sign (x j) * z ^ (j : ℕ)

noncomputable def fourier (n : ℕ) (x : Fin n → Bool) (s : Fin n) : ℂ :=
  evalSign x ((Complex.exp (-2 * Real.pi * Complex.I / n)) ^ (s : ℕ))

noncomputable def smallBall (n : ℕ) (t : ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun x : Fin n → Bool => ∀ s, ‖fourier n x s‖ ≤ t)).card : ℝ) / 2 ^ n

/-- A Hamming-ball lower bound at the proposed cutoff: the factor over the single-vector estimate is superpolynomial (take r of order √n). -/
theorem main : ∀ n : ℕ, 0 < n → ∀ r : ℕ, 2 * (r : ℝ) ≤ Real.sqrt n →
    (n.choose r : ℝ) / 2 ^ n ≤ smallBall n (5 * Real.sqrt n) := by sorry

end OMA.S_mo_208877
