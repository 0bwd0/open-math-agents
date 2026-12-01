import Mathlib

/-! # Sufficient condition for a density matrix to be positive definite
https://mathoverflow.net/questions/496887 -/

namespace OMA.S_mo_496887

open scoped ComplexOrder

abbrev AIndex (n : ℕ) := Fin (2 ^ (n - 1))
abbrev ABIndex (n : ℕ) := AIndex n × Fin 2

def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

def marginal {n : ℕ} (ρ : Matrix (ABIndex n) (ABIndex n) ℂ) :
    Matrix (AIndex n) (AIndex n) ℂ :=
  fun a a' => ∑ b : Fin 2, ρ (a, b) (a', b)

def mu {n : ℕ} (ρ : Matrix (ABIndex n) (ABIndex n) ℂ) (i : Fin 3) : ℂ :=
  Matrix.trace (ρ * Matrix.kronecker (1 : Matrix (AIndex n) (AIndex n) ℂ) (pauli i))

noncomputable def blochLength {n : ℕ} (ρ : Matrix (ABIndex n) (ABIndex n) ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin 3, ‖mu ρ i‖ ^ 2)

-- The counterexample works for every choice of matrix norm: it uses only
-- the fact that the norm is strictly positive on nonzero matrices.
theorem main :
    (∀ N : Matrix (AIndex 2) (AIndex 2) ℂ → ℝ,
      (∀ M, M ≠ 0 → 0 < N M) →
      ∃ ρ : Matrix (ABIndex 2) (ABIndex 2) ℂ,
        ρ.PosSemidef ∧ ρ.trace = 1 ∧ (marginal ρ).PosDef ∧
          blochLength ρ < N (marginal ρ) ∧ ¬ ρ.PosDef) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ ρ : Matrix (ABIndex n) (ABIndex n) ℂ,
      ρ.PosSemidef → ρ.trace = 1 → (ρ.PosDef ↔ ρ.det ≠ 0)) := by sorry

end OMA.S_mo_496887
