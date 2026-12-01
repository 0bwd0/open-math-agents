import OMAStatements.S_mo_145062
import Mathlib
open OMA.S_mo_145062
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_145062.main := by
  intro n hn w z hz hv t ht
  obtain ⟨v, hv, he⟩ := hv
  have eqn (i : Fin (n+1)) := congrFun he i
  have row (i : Fin n) : ∑ j : Fin n, B n w i.succ j.succ * v j.succ = z * v i.succ := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, B, zero_pow] using eqn i.succ
  have hnon : ∃ j : Fin n, v j.succ ≠ 0 := by
    by_contra! h
    have e : v 0 = z * v 0 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, B, h] using eqn 0
    have h0 : v 0 = 0 := by rcases mul_eq_zero.mp (show (z-1)*v 0 = 0 by linear_combination -e) with h' | h' <;> first | exact (hz (sub_eq_zero.mp h')).elim | exact h'
    exact hv (funext (Fin.cases h0 (fun j => h j)))
  obtain ⟨k, hk⟩ := hnon
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n => ‖v j.succ‖ / t^j.val) ⟨k, Finset.mem_univ k⟩
  have bound (j : Fin n) : ‖v j.succ‖ ≤ (t^j.val / t^i.val) * ‖v i.succ‖ := by
    have h := (div_le_div_iff₀ (pow_pos ht j.val) (pow_pos ht i.val)).mp (hi j (Finset.mem_univ j))
    calc
      ‖v j.succ‖ = (‖v j.succ‖ * t^i.val) / t^i.val := by field_simp
      _ ≤ (‖v i.succ‖ * t^j.val) / t^i.val :=
        div_le_div_of_nonneg_right (by simpa [mul_comm] using h) (le_of_lt (pow_pos ht _))
      _ = (t^j.val / t^i.val) * ‖v i.succ‖ := by ring
  have hip : 0 < ‖v i.succ‖ := by
    by_contra! h
    have hh := bound k
    have hprod : t^k.val / t^i.val * ‖v i.succ‖ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (pow_pos ht k.val).le (pow_pos ht i.val).le) h
    exact (not_le_of_gt (norm_pos_iff.mpr hk)) (hh.trans hprod)
  have split := Finset.sum_erase_add Finset.univ (fun j : Fin n => B n w i.succ j.succ * v j.succ) (Finset.mem_univ i)
  have e : (z - B n w i.succ i.succ) * v i.succ = ∑ j ∈ Finset.univ.erase i, B n w i.succ j.succ * v j.succ := by linear_combination -(row i) - split
  refine ⟨i, ?_⟩
  have H : ‖z - B n w i.succ i.succ‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖B n w i.succ j.succ‖ * (t^j.val / t^i.val) := by
    apply (le_of_mul_le_mul_right (a := ‖v i.succ‖) _ hip)
    rw [← norm_mul, e, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound j) (norm_nonneg _)
  simpa only [B, Matrix.of_apply, Fin.val_succ, norm_div, norm_pow, norm_mul, Complex.norm_natCast] using H
