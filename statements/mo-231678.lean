import Mathlib
/-! # Spectral radius of the product of a right stochastic matrix and a block diagonal matrix
https://mathoverflow.net/questions/231678 -/
namespace OMA.S_mo_231678
open Matrix
/-- `m+1` is the block size. Flatten both summands in their usual order. -/
def ea (n m : ℕ) : ((Fin n × Fin m) ⊕ Fin n) ≃ Fin (n*(m+1)) :=
 ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans (finCongr (by ring))
def eb (n m : ℕ) : (Fin (m+1) × Fin n) ≃ Fin (n*(m+1)) := (Equiv.prodComm _ _).trans finProdFinEquiv
noncomputable def structuredA {n m : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) :=
 Matrix.reindex (ea n m) (ea n m) (Matrix.fromBlocks ((g.map Complex.ofReal).kronecker (1 : Matrix (Fin m) (Fin m) ℂ)) 0 0 1)
noncomputable def structuredB {n m : ℕ} (R : Fin n → Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (μ : ℝ) :=
 Matrix.reindex (eb n m) (eb n m) (Matrix.blockDiagonal (fun k => 1 - (μ : ℂ) • R k))
theorem main : ∀ (n m : ℕ), 0 < n → ∀ (g : Matrix (Fin n) (Fin n) ℝ), (∀ i j, 0 ≤ g i j) → (∀ i, ∑ j, g i j = 1) → ∀ (R : Fin n → Matrix (Fin (m+1)) (Fin (m+1)) ℂ), (∀ k, (R k).IsHermitian) → ∃ μ : ℝ, 0 < μ ∧ spectralRadius ℂ (structuredA (m := m) g * structuredB R μ) < 1 := by sorry
end OMA.S_mo_231678
