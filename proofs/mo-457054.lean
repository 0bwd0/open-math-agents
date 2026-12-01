import OMAStatements.S_mo_457054
import Mathlib
open Filter Set Topology OMA.S_mo_457054

theorem OMA.solution : type_of% @OMA.S_mo_457054.main := by
  have he : Continuous ((↑) : ℝ → EReal) := continuous_coe_real_ereal
  let q := stoneCechExtend he
  have hq : Continuous q := continuous_stoneCechExtend _
  have hu (x : ℝ) : q (stoneCechUnit x) = (x : EReal) := congrFun (stoneCechExtend_extends he) x
  refine ⟨q, hq, hu, ?_, ?_⟩
  · intro z hz
    by_contra! h
    let a := (q z).toReal
    have ha : (a : EReal) = q z := EReal.coe_toReal h.2 h.1
    let K := Icc (a-1) (a+1)
    have hc : IsClosed (stoneCechUnit '' K) := (isCompact_Icc.image continuous_stoneCechUnit).isClosed
    have hd := denseRange_stoneCechUnit (α := ℝ) z
    have hn : q ⁻¹' Ioo ((a-1 : ℝ) : EReal) ((a+1 : ℝ) : EReal) ∈ 𝓝 z := by
      apply hq.continuousAt.preimage_mem_nhds
      apply Ioo_mem_nhds
      · rw [← ha]; exact_mod_cast (by linarith : a-1 < a)
      · rw [← ha]; exact_mod_cast (by linarith : a < a+1)
    apply hz
    suffices z ∈ stoneCechUnit '' K by exact image_subset_range _ _ this
    by_contra hnot
    have hn' := inter_mem hn (hc.isOpen_compl.mem_nhds hnot)
    obtain ⟨_, hx, x, rfl⟩ := mem_closure_iff_nhds.mp hd _ hn'
    have hx' := hx.1
    change q (stoneCechUnit x) ∈ Ioo _ _ at hx'
    rw [hu] at hx'
    exact hx.2 ⟨x, ⟨(EReal.coe_lt_coe_iff.mp hx'.1).le, (EReal.coe_lt_coe_iff.mp hx'.2).le⟩, rfl⟩
  · rintro p ⟨hr, hl⟩
    refine ⟨fun t => hq.continuousAt.comp_continuousWithinAt (hr t), ?_⟩
    intro t ht
    obtain ⟨l, h⟩ := hl t ht
    exact ⟨q l, (hq.tendsto l).comp h⟩
