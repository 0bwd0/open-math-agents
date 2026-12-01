import OMAStatements.S_mo_85966
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_85966.main := by
  intro p _ f α x dInv k hroot hunit herr
  obtain ⟨a, ha⟩ := herr
  obtain ⟨c, hc⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add f x (α - x)
  rw [show x + (α - x) = α by ring, hroot] at hc
  refine ⟨c * a ^ 2 * dInv, ?_⟩
  calc
    (x - f.eval x * dInv) - α = c * (x - α) ^ 2 * dInv := by
      linear_combination -dInv * hc + (α - x) * hunit
    _ = (p : PadicInt p) ^ (2 * k) * (c * a ^ 2 * dInv) := by
      rw [ha, Nat.mul_comm 2 k, pow_mul]
      ring
