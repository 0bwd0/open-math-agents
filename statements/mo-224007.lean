import Mathlib

/-!
# Bounds on the number of zeros of a quadratic form
[Source](https://mathoverflow.net/questions/224007)
-/

namespace OMA.S_mo_224007

noncomputable def euclidNorm {n : ℕ} (x : Fin n → ℤ) : ℝ :=
  Real.sqrt (∑ i : Fin n, ((x i : ℝ) ^ 2))

noncomputable def zeroSet {n : ℕ} (Q : QuadraticForm ℤ (Fin n → ℤ)) (T : ℝ) :
    Set (Fin n → ℤ) :=
  {x | euclidNorm x < T ∧ Q x = 0}

noncomputable def zeroSetMod {n : ℕ} (Q : QuadraticForm ℤ (Fin n → ℤ)) (m : ℕ)
    (x₀ : Fin n → ℤ) (T : ℝ) : Set (Fin n → ℤ) :=
  {x ∈ zeroSet Q T | ∀ i, (m : ℤ) ∣ x i - x₀ i}

theorem main :
    ∀ (n : ℕ) (Q : QuadraticForm ℤ (Fin n → ℤ)) (m : ℕ) (x₀ : Fin n → ℤ),
      Q.polarBilin.SeparatingLeft →
      (∃ x, 0 < Q x) →
      (∃ x, Q x < 0) →
      (∃ x, x ≠ 0 ∧ Q x = 0) →
      0 < m →
      (∀ M : ℕ, 0 < M → ∃ x : Fin n → ℤ,
        (∀ i, (m : ℤ) ∣ x i - x₀ i) ∧
        (M : ℤ) ∣ Q x ∧
        (∀ p : ℕ, p.Prime → ∃ i, ¬ ((p : ℤ) ∣ x i))) →
      0 < Filter.liminf
        (fun T : ℝ => ((zeroSetMod Q m x₀ T).ncard : ℝ) / ((zeroSet Q T).ncard : ℝ))
        Filter.atTop := by
  sorry

end OMA.S_mo_224007
