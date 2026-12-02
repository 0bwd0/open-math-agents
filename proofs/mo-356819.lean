import OMAStatements.S_mo_356819

open Matrix OMA.S_mo_356819

theorem OMA.solution : type_of% @OMA.S_mo_356819.main := by
  intro p k a b c
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hleft, hright⟩ := ih
    constructor
    · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      change (upper p a b c ^ k) 0 0 * a + (upper p a b c ^ k) 0 1 * 0 = a ^ (k + 1)
      rw [hleft, mul_zero, add_zero, pow_succ]
    · rw [pow_succ (upper p a b c), Matrix.mul_apply, Fin.sum_univ_two]
      change (a - b) * ((upper p a b c ^ k) 0 0 * c + (upper p a b c ^ k) 0 1 * b) = _
      rw [hleft]
      calc
        (a - b) * (a ^ k * c + (upper p a b c ^ k) 0 1 * b) =
            (a - b) * a ^ k * c + ((a - b) * (upper p a b c ^ k) 0 1) * b := by ring
        _ = c * (a ^ (k + 1) - b ^ (k + 1)) := by
          rw [hright, pow_succ a, pow_succ b]
          ring
