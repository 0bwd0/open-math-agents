import OMAStatements.S_mo_439337
import Mathlib
open Set OMA.S_mo_439337

theorem OMA.solution : type_of% @OMA.S_mo_439337.main := by
  intro g v P hP hp hd _ _ z
  let x := point z
  let d := fun s => ‖x - g s‖
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hdc : Continuous d := (continuous_const.sub hc).norm
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hP.le) hdc.continuousOn
  have hmin (s : ℝ) : d t ≤ d s := by
    obtain ⟨u, hu, he⟩ := hp.exists_mem_Ico hP s 0
    have hu' : u ∈ Icc 0 P := ⟨hu.1, by simpa using hu.2.le⟩
    change d t ≤ ‖x - g s‖
    rw [he]
    exact hm hu'
  let f := fun s => inner ℝ (x - g s) (x - g s)
  have hfm : IsMinOn f univ t := by
    intro s _
    change inner ℝ (x - g t) (x - g t) ≤ inner ℝ (x - g s) (x - g s)
    simp only [real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hmin s) 2
  have hder : HasDerivAt (fun s => x - g s) (-v t) t := (hd t).const_sub x
  have hz := (hfm.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero (hder.inner ℝ hder)
  simp only [inner_neg_left, inner_neg_right] at hz
  rw [real_inner_comm (x - g t) (v t)] at hz
  have horth : inner ℝ (x - g t) (v t) = 0 := by linarith
  refine ⟨t, ht, fun s _ => hmin s, ?_⟩
  intro r _
  constructor
  · rintro ⟨s, _, hs⟩
    exact (hmin s).trans hs
  · intro h
    exact ⟨t, horth, h⟩
