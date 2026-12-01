import Mathlib
/-! # Factorization of symmetric polynomials
https://mathoverflow.net/questions/459632

Use the bialternant formula (partitions padded with zeros, in decreasing order).
Factor the alternating numerator in the ordinary polynomial UFD, then test its
submultisets. Only the candidate divisor needs a symmetry test.
-/
namespace OMA.S_mo_459632
open MvPolynomial
abbrev P (n : ℕ) := MvPolynomial (Fin n) ℚ
abbrev Shape (n : ℕ) := {l : Fin n → ℕ // Antitone l}
noncomputable def alt (n : ℕ) (l : Fin n → ℕ) : P n :=
  Matrix.det (fun i j : Fin n => (X i : P n) ^ (l j + (n-1-j.val)))
noncomputable def num {n : ℕ} (c : Shape n →₀ ℚ) : P n :=
  c.sum fun l a => C a * alt n l.val
noncomputable instance normP (n : ℕ) : NormalizationMonoid (P n) := Classical.choice inferInstance

theorem main : ∀ (n : ℕ), 0 < n → ∀ (c : Shape n →₀ ℚ) (A : P n),
  alt n 0 ≠ 0 → A.IsSymmetric → alt n 0 * A = num c →
  ( (∃ B D : P n, B.IsSymmetric ∧ D.IsSymmetric ∧ ¬ IsUnit B ∧ ¬ IsUnit D ∧ A = B * D) ↔
    num c = 0 ∨ ∃ s : Multiset (P n), s ≤ UniqueFactorizationMonoid.normalizedFactors (num c) ∧
      s.prod.IsSymmetric ∧ ¬ IsUnit s.prod ∧ alt n 0 * s.prod ∣ num c ∧
      ¬ Associated (alt n 0 * s.prod) (num c)) := by sorry
end OMA.S_mo_459632
