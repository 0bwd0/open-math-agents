import Mathlib
/-! # Finding discrete entropy via differential entropy
https://mathoverflow.net/questions/227711

Use the continuous histogram (uniform within each transformed quantizer cell),
not the Gaussian with the covariance of the atoms.
-/
namespace OMA.S_mo_227711
open MeasureTheory Set
abbrev V (n : ℕ) := Fin n → ℝ
abbrev Signs (n : ℕ) := Fin n → Bool
def vertex {n : ℕ} (b : Signs n) : V n := fun i => if b i then 1 else -1
noncomputable def output {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (b : Signs n) := M.mulVec (vertex b)
noncomputable def mass {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (y : V n) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun b => output M b = y)).card : ℝ) / 2^n
noncomputable def discreteH {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ := - ∑ b : Signs n, Real.logb 2 (mass M (output M b)) / 2^n
noncomputable def box {n : ℕ} (a b : V n) : Set (V n) := univ.pi fun i => Ico (a i) (b i)
noncomputable def cell {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (b : Signs n) := M.mulVec '' box (fun i => vertex b i - 1) (fun i => vertex b i + 1)
noncomputable def region {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) := M.mulVec '' box (fun _ => -2) (fun _ => 2)
noncomputable def density {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : V n → ℝ := (region M).indicator (fun _ => (volume.real (region M))⁻¹)
noncomputable def diffH {n : ℕ} (f : V n → ℝ) := - ∫ x, f x * Real.logb 2 (f x)
theorem main : ∀ (n : ℕ), 0 < n → ∀ (M : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, M i j = -1 ∨ M i j = 1) → M.det ≠ 0 →
    discreteH M = n ∧ ∀ b : Signs n,
      volume.real (cell M b) = |M.det| * 2^n ∧
      (∫ x in cell M b, density M x) = mass M (output M b) ∧
      diffH (density M) - Real.logb 2 (volume.real (cell M b)) = discreteH M := by sorry
end OMA.S_mo_227711
