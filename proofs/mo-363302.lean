import OMAStatements.S_mo_363302
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_363302.main := by
  intro G P _ _ _ _ _ _ _ K expP E hK hE eP heP hzero hp d hd H hH hKH
  let coord : G → P := fun g => eP.symm (d.symm g).2
  have hcoord : Continuous coord := by fun_prop
  have hcExp (Y : P) : coord (expP Y) = Y := by
    have he : d (1, eP Y) = expP Y := by simp [hd, heP]
    rw [← he]
    simp [coord]
  obtain ⟨B, hB⟩ := (hH.image hcoord.norm).bddAbove
  apply le_antisymm _ hKH
  intro g hg
  obtain ⟨⟨k, Y⟩, rfl⟩ := d.surjective g
  rw [hd] at hg ⊢
  have hy : (Y : G) ∈ H := by
    simpa using H.mul_mem (H.inv_mem (hKH k.property)) hg
  have hz : (eP.symm Y) = 0 := by
    by_contra hn
    have hpos : 0 < ‖eP.symm Y‖ := norm_pos_iff.mpr hn
    obtain ⟨n, hn'⟩ := exists_nat_gt (B / ‖eP.symm Y‖)
    have hlt := (div_lt_iff₀ hpos).mp hn'
    have hmem : expP ((n : ℝ) • eP.symm Y) ∈ H := by
      rw [hp, ← heP, eP.apply_symm_apply]
      exact H.pow_mem hy n
    have hle : ‖coord (expP ((n : ℝ) • eP.symm Y))‖ ≤ B := hB ⟨_, hmem, rfl⟩
    rw [hcExp, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hle
    exact (not_lt_of_ge hle) hlt
  have hY : Y = eP 0 := by simpa using congrArg eP hz
  rw [hY]
  simp [heP, hzero]
