import Mathlib

/-! # Solve Huber's M-Estimation using quadratic programming
https://mathoverflow.net/questions/291959
-/
namespace OMA.S_mo_291959

noncomputable def huber (g t : ℝ) : ℝ := if |t| < g then t^2 / (2*g) else |t| - g/2

def residual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) (i : Fin m) := b i - ∑ j, A i j * x j

noncomputable def obj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (g a : ℝ) (x : Fin n → ℝ) := (∑ i, huber g (residual A b x i)) + a * ∑ j, |x j|

noncomputable def qp {m n : ℕ} (g a : ℝ) (u v : Fin n → ℝ) (p q : Fin m → ℝ) := (∑ i, (p i ^ 2 / (2*g) + (q i - g/2))) + a * ∑ j, (u j + v j)

def feasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (g : ℝ) (u v : Fin n → ℝ) (p q : Fin m → ℝ) := (∀ j, 0 ≤ u j ∧ 0 ≤ v j) ∧ ∀ i, -p i - q i ≤ residual A b (u-v) i ∧ residual A b (u-v) i ≤ p i + q i ∧ 0 ≤ p i ∧ p i ≤ g ∧ 0 ≤ q i

theorem main : ∀ (m n : ℕ), 0 < m → 0 < n → ∀ (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (g a : ℝ), 0 < g → 0 ≤ a → ∀ x : Fin n → ℝ,
    IsLeast {z : ℝ | ∃ u v p q, u-v = x ∧ feasible A b g u v p q ∧ z = qp g a u v p q} (obj A b g a x - m * (g/2)) := by sorry

end OMA.S_mo_291959
