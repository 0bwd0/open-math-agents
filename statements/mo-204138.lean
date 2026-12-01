import Mathlib

/-!
# Smallest degree of approximating polynomial
[Source](https://mathoverflow.net/questions/204138)
-/

namespace OMA.S_mo_204138

noncomputable def M (ε : ℝ) : ℝ :=
  ((1 + ε) / (3 * ε - 1)) ^ 2

def MapsInterval (h : Polynomial ℝ) (a b c d : ℝ) : Prop :=
  h.eval 0 = 0 ∧ ∀ x ∈ Set.Icc a b, h.eval x ∈ Set.Icc c d

theorem main :
    (∀ ε ∈ Set.Ico ((1 : ℝ) / 2) 1, ∀ k : ℕ,
      (∃ h : Polynomial ℝ, h.natDegree ≤ k ∧ MapsInterval h (1 - ε) (1 + ε) 1 (M ε)) ↔
        (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (1 / ε) ≥ (M ε + 1) / (M ε - 1)) ∧
    (∀ ε ∈ Set.Ico ((1 : ℝ) / 2) 1, ∀ k : ℕ,
      (∃ h : Polynomial ℝ, h.natDegree ≤ k ∧ MapsInterval h 1 (M ε) (1 - ε) (1 + ε)) ↔
        (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval ((M ε + 1) / (M ε - 1)) ≥ 1 / ε) ∧
    (∀ D : ℕ, ∃ ε₀ ∈ Set.Ico ((1 : ℝ) / 2) 1, ∀ ε ∈ Set.Ico ε₀ 1,
      ¬ ∃ h : Polynomial ℝ, h.natDegree ≤ D ∧ MapsInterval h (1 - ε) (1 + ε) 1 (M ε)) ∧
    (∀ ε ∈ Set.Ico ((1 : ℝ) / 2) 1,
      (∃ h : Polynomial ℝ, h.natDegree ≤ 2 ∧ MapsInterval h 1 (M ε) (1 - ε) (1 + ε)) ∧
      ((∃ h : Polynomial ℝ, h.natDegree ≤ 1 ∧ MapsInterval h 1 (M ε) (1 - ε) (1 + ε)) ↔
        (3 : ℝ) / 5 ≤ ε)) := by
  sorry

end OMA.S_mo_204138
