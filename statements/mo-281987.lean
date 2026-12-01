import Mathlib
/-! # Train intersection problem with unequal speeds
https://mathoverflow.net/questions/281987 -/
namespace OMA.S_mo_281987

/-- Starting coordinate on the edge of the square, for a signed velocity. -/
noncomputable def edge (L v : ℝ) : ℝ := if 0 < v then 0 else L

/-- Vertical train i and horizontal train j occupy their crossing at a common time,
measured from their respective scheduled departures. -/
def sched {m n : ℕ} (L : ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ)
    (v : Fin m → ℝ) (w : Fin n → ℝ) : Prop :=
  ∃ (a : Fin m → ℝ) (b : Fin n → ℝ), ∀ i j, ∃ t : ℝ,
    a i ≤ t ∧ b j ≤ t ∧ edge L (v i) + v i * (t - a i) = y j ∧
      edge L (w j) + w j * (t - b j) = x i

theorem main : ∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (L : ℝ), 0 < L →
    ∀ (x : Fin m → ℝ) (y : Fin n → ℝ), Function.Injective x → Function.Injective y →
    (∀ i, x i ∈ Set.Icc 0 L) → (∀ j, y j ∈ Set.Icc 0 L) →
    (∀ (v : Fin m → ℝ) (w : Fin n → ℝ), (∀ i, v i ≠ 0) → (∀ j, w j ≠ 0) →
      (sched L x y v w ↔ ∀ i k j l,
        (y j - y l) * ((v i)⁻¹ - (v k)⁻¹) = (x i - x k) * ((w j)⁻¹ - (w l)⁻¹))) ∧
    (∀ (i₀ : Fin m) (j₀ : Fin n) (r : ℝ), 0 < r → ∃ (v : Fin m → ℝ) (w : Fin n → ℝ),
      (∀ i, 0 < v i) ∧ (∀ j, 0 < w j) ∧ Function.Injective v ∧ Function.Injective w ∧
      v i₀ / w j₀ = r ∧ sched L x y v w) := by sorry
end OMA.S_mo_281987
