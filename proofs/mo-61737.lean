import OMAStatements.S_mo_61737
import Mathlib
open OMA.S_mo_61737

theorem OMA.solution : type_of% @OMA.S_mo_61737.main := by
  intro b hb
  let L := b • ContinuousLinearMap.fst ℝ ℝ ℝ
  refine ⟨L, L.contDiff, ?_, ?_⟩
  · intro x y h
    have hy := lt_of_lt_of_le hb h
    have hr : 1 ≤ y / b := (one_le_div hb).2 h
    have he : Real.cosh (Real.log (y/b)) = 1 + (y-b)^2/(2*y*b) := by
      rw [Real.cosh_eq, Real.exp_log (div_pos hy hb), Real.exp_neg, Real.exp_log (div_pos hy hb)]
      field_simp
      <;> ring
    have hn := Real.log_nonneg hr
    have hd : coreDist b x y = Real.log (y/b) := by
      let f := fun u : ℝ => Real.arcosh (1 + ((x-u)^2 + (y-b)^2)/(2*y*b))
      have hl (u : ℝ) : Real.log (y/b) ≤ f u := by
        unfold f
        rw [← Real.arcosh_cosh hn]
        apply (Real.arcosh_le_arcosh (Real.cosh_pos _) (by positivity)).2
        rw [he]
        gcongr
        linarith [sq_nonneg (x-u)]
      change (⨅ u, f u) = _
      apply le_antisymm
      · apply (ciInf_le (show BddBelow (Set.range f) from ⟨_, Set.forall_mem_range.mpr hl⟩) x).trans
        simp only [f, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add, ← he, Real.arcosh_cosh hn, le_refl]
      · exact le_ciInf hl
    rw [hd, Real.exp_neg, Real.exp_log (div_pos hy hb)]
    change b * y⁻¹ = _
    field_simp
  · intro x
    have hd := L.hasFDerivAt (x := ((0,x) : ℝ × ℝ))
    rw [hd.fderiv]
    have hv : L (1,0) = b := by simp [L]
    refine ⟨by simp [L], hv, ?_⟩
    intro hz
    rw [hz] at hv
    exact hb.ne' hv.symm
