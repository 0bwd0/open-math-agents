import OMAStatements.S_mo_161226
import Mathlib

/-!
Pure algebra with `F * F = F` and `star F = F`; the tracial state is not needed.
Write `c z = z F - F z`. Every `z` splits as `(z - c (c z)) + c (c z)`, and
`c (z - c (c z)) = 0`. If `z = c w` also commutes with `F`, then `F z F = 0` gives `F z = 0`,
`z F = 0`, and `z - F z - z F + F z F = 0` gives `z = 0`. For the inequality, with `x = c w`
and `y = x F - F x`, one checks `star y * y = star x * x`, so both norms are equal.
-/

theorem OMA.solution : type_of% @OMA.S_mo_161226.main := by
  intro B _ _ _ τ _ _ _ F hF _
  have hFF : F * F = F := hF.isIdempotentElem
  have hs : star F = F := hF.isSelfAdjoint.star_eq
  have hFF' : ∀ z : B, F * (F * z) = F * z := fun z => by rw [← mul_assoc, hFF]
  have hc : ∀ z : B, OMA.S_mo_161226.comm F z = z * F - F * z := fun z => by
    simp [OMA.S_mo_161226.comm]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Submodule.disjoint_def]
    intro z hk hr
    rw [LinearMap.mem_ker, hc, sub_eq_zero] at hk
    obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hr
    rw [hc] at hw
    have hFzF : F * z * F = 0 := by
      rw [← hw]
      simp only [mul_sub, sub_mul, mul_assoc, hFF, hFF', sub_self]
    have hFz : F * z = 0 := by
      have h := hFzF
      rwa [mul_assoc, hk, ← mul_assoc, hFF] at h
    have hzF : z * F = 0 := hk.trans hFz
    have hG : z - F * z - z * F + F * z * F = 0 := by
      rw [← hw]
      simp only [mul_sub, sub_mul, mul_assoc, hFF, hFF']
      abel
    rw [hFzF, hFz, hzF, sub_zero, sub_zero, add_zero] at hG
    exact hG
  · rw [codisjoint_iff_le_sup]
    intro z _
    rw [Submodule.mem_sup]
    refine ⟨z - OMA.S_mo_161226.comm F (OMA.S_mo_161226.comm F z), ?_,
      OMA.S_mo_161226.comm F (OMA.S_mo_161226.comm F z), LinearMap.mem_range_self _ _,
      sub_add_cancel _ _⟩
    rw [LinearMap.mem_ker]
    simp only [hc, mul_sub, sub_mul, mul_assoc, hFF, hFF']
    abel
  · intro p _ x hx
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.1 hx
    rw [hc]
    have key : star ((w * F - F * w) * F - F * (w * F - F * w)) *
        ((w * F - F * w) * F - F * (w * F - F * w)) = star (w * F - F * w) * (w * F - F * w) := by
      simp only [star_sub, star_mul, hs, mul_sub, sub_mul, mul_assoc, hFF, hFF']
      abel
    apply le_of_eq
    unfold OMA.S_mo_161226.lpNorm
    rw [key]
