import Mathlib
/-! # Should a neural network architecture change after a pass in gradient descent?
https://mathoverflow.net/questions/471538 -/
namespace OMA.S_mo_471538
abbrev V := Fin 2 → ℝ
abbrev W := Matrix (Fin 2) (Fin 2) ℝ
noncomputable def pre (w : W) (x : V) (r : Fin 2) : ℝ := ∑ j, w r j * x j
noncomputable def net (σ : ℝ → ℝ) (w : W) (x : V) : V := fun r => σ (pre w x r)
noncomputable def cost {n : ℕ} (σ : ℝ → ℝ) (X Y : Fin n → V) (w : W) : ℝ :=
  ∑ i, ∑ r, (Y i r - net σ w (X i) r)^2
noncomputable def shift (w : W) (r j : Fin 2) (t : ℝ) : W :=
  fun s k => w s k + (if s = r ∧ k = j then t else 0)
noncomputable def grad (c : W → ℝ) (w : W) : W := fun r j => deriv (fun t => c (shift w r j t)) 0
noncomputable def back {n : ℕ} (σ : ℝ → ℝ) (X Y : Fin n → V) (w : W) : W := fun r j =>
  ∑ i, 2 * (net σ w (X i) r - Y i r) * deriv σ (pre w (X i) r) * X i j
theorem main : ∀ (n : ℕ) (X Y : Fin n → V) (σ : ℝ → ℝ) (w : W)
    (_ : ∀ i r, DifferentiableAt ℝ σ (pre w (X i) r)) (η : ℝ),
    grad (cost σ X Y) w = back σ X Y w ∧
    ∀ x r, net σ (w - η • grad (cost σ X Y) w) x r =
      σ (∑ j, (w r j - η * back σ X Y w r j) * x j) := by sorry
end OMA.S_mo_471538
