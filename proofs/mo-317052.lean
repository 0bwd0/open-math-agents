import OMAStatements.S_mo_317052
import Mathlib

open OMA.S_mo_317052

theorem OMA.solution : type_of% @OMA.S_mo_317052.main := by
  classical
  intro N hN p hp
  let v (s : Fin N → Bool) (i : Fin N) : Space := if s i then p i else -p i
  let total (s : Fin N → Bool) := ∑ i, v s i
  obtain ⟨s, _, hs⟩ := Finset.univ.exists_max_image (fun s => ‖total s‖) Finset.univ_nonempty
  have hv (i : Fin N) : ‖v s i‖ = 1 := by simp [v, apply_ite norm, hp]
  have hdot (i : Fin N) : 1 ≤ inner ℝ (total s) (v s i) := by
    let t := Function.update s i (!(s i))
    have hterm (j : Fin N) : v t j = v s j - (if j = i then (2 : ℝ) • v s i else 0) := by
      by_cases he : j = i
      · subst j
        cases hb : s i <;> simp [t, v, hb, two_smul] <;> abel
      · simp [v, t, he]
    have heq : total t = total s - (2 : ℝ) • v s i := by
      simp [total, hterm, Finset.sum_sub_distrib]
    have h := hs t (Finset.mem_univ t)
    rw [heq] at h
    have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hv] at hh
    norm_num at hh
    linarith
  have hpos : 0 < ‖total s‖ := by
    by_contra! h
    have hz := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    have hi := hdot ⟨0, hN⟩
    norm_num [hz] at hi
  have hnorm : ‖total s‖ ≤ (N : ℝ) := by
    simpa [total, hv] using norm_sum_le Finset.univ (v s)
  refine ⟨‖total s‖⁻¹ • total s, ?_, ?_⟩
  · simp [norm_smul, hpos.ne']
  intro i
  apply Real.sqrt_le_sqrt
  have hi := hdot i
  have hu : 1 ≤ |inner ℝ (p i) (total s)| := by
    rw [real_inner_comm] at hi
    cases hb : s i <;> simp [v, hb] at hi
    · exact le_trans hi (neg_le_abs _)
    · exact le_trans hi (le_abs_self _)
  have ha : 1 / (N : ℝ) ≤ |inner ℝ (p i) (‖total s‖⁻¹ • total s)| := by
    rw [real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    calc
      1 / (N : ℝ) ≤ 1 / ‖total s‖ := one_div_le_one_div_of_le hpos hnorm
      _ ≤ _ := by simpa [one_div] using mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hpos.le)
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (N : ℝ)) ha 2
  rw [sq_abs] at hsq
  linarith
