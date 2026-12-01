import OMAStatements.S_mo_469818
import Mathlib
open OMA.S_mo_469818
private theorem nz {n} (b j : Ixd n) : phase b j ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
private theorem test {n} (V : Mat n) (a b : Ixd n) :
  pauli a b * V + V * pauli a b = 0 ↔ ∀ i j, V (i+a) (j+a) = -(phase b i * V i j) / phase b j := by
  have entry (i j : Ixd n) : (pauli a b * V + V * pauli a b) (i+a) j = phase b i * V i j + V (i+a) (j+a) * phase b j := by
    simp [Matrix.mul_apply, pauli, ite_mul, mul_ite]
  constructor
  · intro h i j
    have e := entry i j
    rw [h] at e
    apply (eq_div_iff (nz b j)).2
    change (0 : ℂ) = _ at e
    linear_combination -e
  · intro h
    ext k j
    obtain ⟨i, rfl⟩ : ∃ i, k = i + a := ⟨k-a, by simp⟩
    rw [entry]
    have e := (eq_div_iff (nz b j)).1 (h i j)
    change _ = (0 : ℂ)
    linear_combination e

theorem OMA.solution : type_of% @OMA.S_mo_469818.main := by
  intro n A B hA hB
  have ar := Unitary.mul_star_self_of_mem hA
  have al := Unitary.star_mul_self_of_mem hA
  have br := Unitary.mul_star_self_of_mem hB
  have bl := Unitary.star_mul_self_of_mem hB
  have cB (X : Mat n) : B * (star B * X) = X := by rw [← mul_assoc, br, one_mul]
  have dB (X : Mat n) : star B * (B * X) = X := by rw [← mul_assoc, bl, one_mul]
  let V := B * star A
  have equivP (P : Mat n) : star A * P * A + star B * P * B = 0 ↔ P * V + V * P = 0 := by
    constructor
    · intro h
      have e := congrArg (fun M : Mat n => B * M * star A) h
      simp only [mul_add, add_mul, mul_zero, zero_mul, mul_assoc, ar, mul_one, cB] at e
      simpa only [V, mul_assoc, add_comm] using e
    · intro h
      have e := congrArg (fun M : Mat n => star B * M * A) h
      simp only [V, mul_add, add_mul, mul_zero, zero_mul, mul_assoc, al, mul_one, dB] at e
      simpa only [mul_assoc, add_comm] using e
  have criterion (a b : Ixd n) := (equivP (pauli a b)).trans (test V a b)
  refine ⟨fun a b _ => criterion a b, ?_⟩
  intro allP
  have one : (1 : Ixd n) ≠ 0 := one_ne_zero
  have x := (criterion 1 0).1 (allP 1 0 (Or.inl one))
  have z := (criterion 0 1).1 (allP 0 1 (Or.inr one))
  have xz := (criterion 1 1).1 (allP 1 1 (Or.inl one))
  have vz : V = 0 := by
    ext i j
    have x' := x i j
    simp [phase] at x'
    have z' := (eq_div_iff (nz 1 j)).1 (z i j)
    simp only [add_zero] at z'
    have w := (eq_div_iff (nz 1 j)).1 (xz i j)
    rw [x', neg_mul] at w
    have t : V i j * phase 1 j = 0 := by linear_combination (z' - w) / 2
    exact (mul_eq_zero.mp t).resolve_right (nz 1 j)
  have e := congrArg (fun M : Mat n => star B * M * A) vz
  simp only [V, mul_assoc, al, dB, zero_mul, mul_zero] at e
  exact one_ne_zero e
