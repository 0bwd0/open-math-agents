import Mathlib
/-! # Tips for how I can proceed with my Lie theoretical problem?
https://mathoverflow.net/questions/469818

Use the shift-clock convention for the generalized Pauli matrices in dimension n+2.
Overall Pauli phases do not affect cancellation. We give an entrywise test on the
relative unitary for each Pauli, and rule out simultaneous cancellation.
-/
namespace OMA.S_mo_469818
abbrev Ixd (n : ℕ) := Fin (n+2)
abbrev Mat (n : ℕ) := Matrix (Ixd n) (Ixd n) ℂ
noncomputable def phase {n : ℕ} (b j : Ixd n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n+2 : ℕ)) ^ (b.val * j.val)
noncomputable def pauli {n : ℕ} (a b : Ixd n) : Mat n :=
  fun i j => if i = j + a then phase b j else 0

theorem main : ∀ (n : ℕ) (A B : Mat n), A ∈ Matrix.unitaryGroup _ ℂ → B ∈ Matrix.unitaryGroup _ ℂ →
  (let V := B * star A; ∀ a b : Ixd n, a ≠ 0 ∨ b ≠ 0 →
    (star A * pauli a b * A + star B * pauli a b * B = 0 ↔
      ∀ i j, V (i+a) (j+a) = -(phase b i * V i j) / phase b j)) ∧
  ¬ (∀ a b : Ixd n, a ≠ 0 ∨ b ≠ 0 → star A * pauli a b * A + star B * pauli a b * B = 0) := by sorry
end OMA.S_mo_469818
