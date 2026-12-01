import Mathlib

/-!
# Largest Fourier coefficient of sparse boolean function
[Source](https://mathoverflow.net/questions/204519)
-/

namespace OMA.S_mo_204519

/-- The Walsh-Hadamard (Fourier) coefficient of `f : GF(2)^n → ℤ` at frequency `γ`. -/
def walshHadamard {n : ℕ} (f : (Fin n → ZMod 2) → ℤ) (γ : Fin n → ZMod 2) : ℤ :=
  ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct x γ).val * f x

theorem main :
    ∀ (n t m : ℕ) (f : (Fin n → ZMod 2) → ℤ),
      (∀ x, f x = 0 ∨ f x = 1) →
      (∑ x, f x) = (t : ℤ) →
      1 ≤ m →
      m ≤ n →
      m ≤ t →
      t + 1 < 2 ^ (n - m + 1) + m →
      ∃ γ : Fin n → ZMod 2, γ ≠ 0 ∧ (m : ℤ) ≤ |walshHadamard f γ| := by
  sorry

end OMA.S_mo_204519
