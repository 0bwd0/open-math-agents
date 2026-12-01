import Mathlib

/-! # The Möbius function as eigenvalues
https://mathoverflow.net/questions/345963 -/
namespace OMA.S_mo_345963

noncomputable def A (N m : ℕ) (s : ℂ) : Matrix (Fin N) (Fin N) ℝ := fun i j =>
  if (i.val+1).Coprime (j.val+1) then Real.exp^[m] ((1 / ((i.val+1 : ℕ) : ℂ)^s).re) else 0

open Filter in
theorem main : ∀ N : ℕ, 0 < N → ∀ s : ℂ, ∃ l : ℕ → Fin N → ℝ,
    (∀ m, (A N m s).charpoly = ∏ i, (Polynomial.X - Polynomial.C (l m i))) ∧
    ∀ i, Tendsto (fun m => Real.sign (l m i) * Real.log^[m] |l m i|) atTop
      (nhds (((ArithmeticFunction.moebius (i.val+1) : ℂ) / ((i.val+1 : ℕ) : ℂ)^s).re)) := by sorry
end OMA.S_mo_345963
