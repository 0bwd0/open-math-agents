import Mathlib

/-!
# Non-linear positive map
[Source](https://mathoverflow.net/questions/211274)
-/

namespace OMA.S_mo_211274

open scoped ComplexOrder Matrix

/-- The `k`-th amplification of a (possibly nonlinear) map `Φ` on `n × n` complex matrices,
applied blockwise to a `(Fin k × Fin n) × (Fin k × Fin n)` block matrix. -/
def amplify {n : ℕ} (k : ℕ) (Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
    (M : Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ) :
    Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ :=
  fun i j => Φ (fun a b => M (i.1, a) (j.1, b)) i.2 j.2

/-- A (possibly nonlinear) map `Φ` is `k`-positive in the Ando–Choi sense if its `k`-th
amplification preserves positive semidefiniteness. -/
def IsKPositive {n : ℕ} (k : ℕ)
    (Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ M : Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ, M.PosSemidef → (amplify k Φ M).PosSemidef

/-- A (possibly nonlinear) map `Φ` is completely positive in the Ando–Choi sense if it is
`k`-positive for every `k : ℕ`. -/
def IsCompletelyPositive {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ k : ℕ, IsKPositive k Φ

theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ,
      (¬ ∀ A B, Φ (A + B) = Φ A + Φ B) ∧
      (∀ A, A.PosSemidef → (Φ A).PosSemidef) ∧
      (∀ A, Φ Aᴴ = (Φ A)ᴴ) ∧
      (∃ A, A.PosSemidef ∧ ∀ c : ℂ, Φ A ≠ c • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
      ¬ IsCompletelyPositive Φ := by
  sorry

end OMA.S_mo_211274
