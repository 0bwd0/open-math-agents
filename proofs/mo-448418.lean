import OMAStatements.S_mo_448418
import Mathlib

open MeasureTheory Set OMA.S_mo_448418

theorem OMA.solution : type_of% @OMA.S_mo_448418.main := by
  intro f a c δ M k n p hf hδ hc hca hb hk hn hkc hp hgrid hend hmesh
  have hp0 : p 0 = 0 := by simpa using hgrid 0 (Nat.zero_le k)
  let v (j : ℕ) := variation f (p j) (p (j+1) - p j)
  have hv (j : ℕ) (y : ℝ) (h : y ∈ Icc (p j) (p (j+1))) : |f y - f (p j)| ≤ v j := by
    rw [abs_sub_comm]
    apply le_csSup (isCompact_Icc.bddAbove_image ((continuous_const.sub hf).abs.continuousOn))
    refine ⟨y, ?_, rfl⟩
    simpa only [add_sub_cancel] using h
  have chain (j : ℕ) : |f (p j) - f 0| ≤ ∑ l ∈ Finset.range j, v l := by
    induction j with
    | zero => simp [hp0]
    | succ j ih =>
      rw [Finset.sum_range_succ, add_comm _ (v j)]
      exact (abs_sub_le _ (f (p j)) _).trans (add_le_add (hv j _ ⟨hp (Nat.le_succ j), le_rfl⟩) ih)
  let q (i : ℕ) := p (k+i)
  let g (x : ℝ) := f x - f 0
  have hg : Continuous g := hf.sub continuous_const
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := n) (a := q) (fun i _ => hg.intervalIntegrable (μ := volume) (q i) (q (i+1)))
  have hq0 : q 0 = (k : ℝ) * δ := by simpa [q] using hgrid k le_rfl
  change |∫ x in (k : ℝ) * δ..c, g x| ≤ _
  rw [← hq0, ← hend, ← hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  let j := k+i
  have hj : p j ≤ p (j+1) := hp (Nat.le_succ j)
  have H : ∀ x ∈ uIoc (p j) (p (j+1)), ‖g x‖ ≤ min (M + |f 0|) (∑ l ∈ Finset.range (j+1), v l) := by
    intro x hx
    rw [uIoc_of_le hj] at hx
    have hx0 : 0 ≤ x := hp0 ▸ (hp (Nat.zero_le j)).trans hx.1.le
    have hin := Finset.mem_range.mp hi
    have hxc : x ≤ c := hend ▸ hx.2.trans (hp (show j+1 ≤ k+n by dsimp [j]; omega))
    change |f x - f 0| ≤ _
    apply le_min
    · exact (abs_sub _ _).trans (add_le_add (hb x ⟨hx0, hxc.trans hca.le⟩) le_rfl)
    · rw [Finset.sum_range_succ, add_comm _ (v j)]
      exact (abs_sub_le _ (f (p j)) _).trans (add_le_add (hv j x ⟨hx.1.le,hx.2⟩) (chain j))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const H
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hj), mul_comm] at h
  exact h
