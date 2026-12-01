import OMAStatements.S_mo_197975
import Mathlib
open Polynomial OMA.S_mo_197975

theorem OMA.solution : type_of% @OMA.S_mo_197975.main := by
  intro m r P h
  have eqn (w : Fin m → ℂ) (z t : ℂ) : jet r P w z t = (slice P w).eval (z + t) := by
    let q := taylor z (slice P w)
    have hdeg : q.natDegree ≤ r := by
      dsimp [q]
      rw [natDegree_taylor]
      exact le_trans (Polynomial.natDegree_map_le) h
    rw [add_comm z t, ← taylor_eval]
    change jet r P w z t = q.eval t
    rw [eval_eq_sum_range]
    unfold jet
    simp_rw [← taylor_coeff]
    symm
    apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (Nat.add_le_add_right hdeg 1))
    · intro i hi
      have hi' := (Finset.mem_sdiff.mp hi).2
      simp only [Finset.mem_range, not_lt] at hi'
      rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i), zero_mul]
    · intro i hi
      rfl
  refine ⟨eqn, ?_⟩
  intro hs w hw z t hz ht
  rw [eqn]
  apply hs w hw
  rw [Complex.add_im]
  linarith
