import OMAStatements.S_mo_184838
import Mathlib

namespace OMA.P184838

theorem choices_length (i : ℕ) (hi : 2 ≤ i) : (OMA.S_mo_184838.choices i).length = i / 2 := by
  unfold OMA.S_mo_184838.choices
  rw [if_neg (by omega)]
  simp

theorem seqs_length_succ (n : ℕ) :
    (OMA.S_mo_184838.seqs (n + 1)).length =
      (OMA.S_mo_184838.seqs n).length * (OMA.S_mo_184838.choices (n + 1)).length := by
  rw [OMA.S_mo_184838.seqs, List.length_flatMap]
  simp [List.sum_replicate, mul_comm]

theorem seqs_length (n : ℕ) :
    (OMA.S_mo_184838.seqs (2 * n + 1)).length = (n.factorial) ^ 2 ∧
      (OMA.S_mo_184838.seqs (2 * n + 2)).length = n.factorial * (n + 1).factorial := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : (OMA.S_mo_184838.seqs (2 * (k + 1) + 1)).length =
        (OMA.S_mo_184838.seqs (2 * k + 2)).length * (k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, seqs_length_succ,
        choices_length _ (by omega)]
      congr 1
      omega
    have h2 : (OMA.S_mo_184838.seqs (2 * (k + 1) + 2)).length =
        (OMA.S_mo_184838.seqs (2 * (k + 1) + 1)).length * (k + 2) := by
      rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by ring, seqs_length_succ,
        choices_length _ (by omega)]
      congr 1
      omega
    have e1 : (OMA.S_mo_184838.seqs (2 * (k + 1) + 1)).length = (k + 1).factorial ^ 2 := by
      rw [h1, ih.2, Nat.factorial_succ k]
      ring
    refine ⟨e1, ?_⟩
    rw [h2, e1, Nat.factorial_succ (k + 1)]
    ring

end OMA.P184838

theorem OMA.solution : type_of% @OMA.S_mo_184838.main := by
  refine ⟨OMA.P184838.seqs_length, ?_⟩
  decide +kernel
