import Mathlib

/-! # Volume of intersection of a ball and cube with arbitrary position in n dimensions
https://mathoverflow.net/questions/292113

Use Cartesian coordinates split as n horizontal coordinates and one vertical coordinate.
-/
namespace OMA.S_mo_292113
open Set MeasureTheory

noncomputable def residual {n : ℕ} (r : ℝ) (c u : Fin n → ℝ) : ℝ :=
  r^2 - ∑ i, (u i - c i)^2

def cube (n : ℕ) : Set (Fin n → ℝ) := Icc (fun _ => 0) (fun _ => 1)

theorem main : ∀ (n : ℕ) (r : ℝ), 0 < r → ∀ (c : Fin n → ℝ) (b : ℝ),
  volume {p : (Fin n → ℝ) × ℝ | p.1 ∈ cube n ∧ p.2 ∈ Icc 0 1 ∧
    (∑ i, (p.1 i - c i)^2) + (p.2 - b)^2 ≤ r^2} =
  ∫⁻ u in cube n, ENNReal.ofReal (min 1 (b + Real.sqrt (residual r c u)) -
    max 0 (b - Real.sqrt (residual r c u))) := by sorry
end OMA.S_mo_292113
