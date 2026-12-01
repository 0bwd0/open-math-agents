import Mathlib

/-! # Can one estimate the distribution of eigenvalues of a matrix by its Cauchy/Stieltje transform?
https://mathoverflow.net/questions/208019 -/
namespace OMA.S_mo_208019

noncomputable def top {n : ℕ} (x : Fin (n+1) → ℝ) := Finset.univ.sup' Finset.univ_nonempty x
noncomputable def cauchy {n : ℕ} (x : Fin (n+1) → ℝ) (t : ℝ) := ∑ i, 1 / (t - x i)
def Threshold {n : ℕ} (x : Fin (n+1) → ℝ) (e t : ℝ) : Prop :=
  top x < t ∧ cauchy x t = e ∧ ∀ s ≥ t, cauchy x s ≤ e

theorem main : ∀ (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hA : A.IsHermitian)
    (v : Fin (n+1) → ℝ) (hB : (A + Matrix.vecMulVec v v).IsHermitian) (e : ℝ), 0 < e →
    let x := hA.eigenvalues
    let y := hB.eigenvalues
    ∃ t u : ℝ, Threshold x e t ∧ Threshold y e u ∧
      |(u - t) - (top y - top x)| ≤ (n : ℝ) / e := by sorry
end OMA.S_mo_208019
