import OMAStatements.S_mo_344658
import Mathlib
open OMA.S_mo_344658 Set Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_344658.main := by
  intro n hn C U f G hC hc hl hu hUC hf hG hs honto hreg
  rw [contDiff_iff_contDiffAt]
  intro y
  obtain ⟨x, hx, rfl⟩ := honto y
  obtain ⟨A, hA⟩ := hreg x hx
  have hg := (hG x hx).contDiffAt (hu.mem_nhds hx)
  have h0 : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let L := hg.localInverse hA h0
  have hL : ContDiffAt ℝ ⊤ L (G x) := hg.to_localInverse hA h0
  have he : L (G x) = x := hg.localInverse_apply_image hA h0
  have hstrict := hg.hasStrictFDerivAt h0
  rw [hA.fderiv] at hstrict
  have hR : ∀ᶠ t in 𝓝 (G x), G (L t) = t := hstrict.eventually_right_inverse
  have hU : ∀ᶠ t in 𝓝 (G x), L t ∈ U := hL.continuousAt (hu.mem_nhds (he.symm ▸ hx))
  have hcomp : ContDiffAt ℝ ⊤ f (L (G x)) := by
    rw [he]
    exact (hf x hx).contDiffAt (hu.mem_nhds hx)
  have hsm : ContDiffAt ℝ ⊤ (fun t => inner ℝ (L t) t - f (L t)) (G x) :=
    (hL.inner ℝ contDiffAt_id).sub (hcomp.comp _ hL)
  apply hsm.congr_of_eventuallyEq
  filter_upwards [hR,hU] with t ht htu
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨L t, hUC htu, rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    have H := hs (L t) htu z hz
    rw [ht, inner_sub_left] at H
    linarith
