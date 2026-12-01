import OMAStatements.S_mo_418004
import Mathlib

open Filter MeasureTheory Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_418004.main := by
  let σ : ℝ → ℝ := fun x => if x < 0 then -1 else 1
  have hm : Monotone σ := by
    intro x y h
    dsimp [σ]
    split_ifs <;> linarith
  refine ⟨σ, ?_, ?_, ?_⟩
  · apply MonotoneOn.boundedVariationOn (C := 1) (hm.monotoneOn univ)
    intro x _
    dsimp [σ]
    split_ifs <;> norm_num
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x ξ
    dsimp [σ]
    split_ifs <;> simp
  · rintro ⟨s,c,hc,hl,he,ht⟩
    obtain ⟨n, hn⟩ := (ht.eventually_lt_const (show (0 : ENNReal) < 1 by norm_num)).exists
    have hit (a b : ℝ) (hab : b - a = 1) : ∃ x ∈ Ioo a b, s n x = σ x := by
      by_contra! h
      have hs : Ioo a b ⊆ {x | s n x ≠ σ x} := fun x hx => h x hx
      have hv := measure_mono (μ := volume) hs
      rw [Real.volume_Ioo, hab, ENNReal.ofReal_one] at hv
      exact hn.not_ge hv
    obtain ⟨a, ha, ea⟩ := hit (-1) 0 (by norm_num)
    obtain ⟨b, hb, eb⟩ := hit 0 1 (by norm_num)
    have hsa : s n a = -1 := ea.trans (if_pos ha.2)
    have hsb : s n b = 1 := eb.trans (if_neg (not_lt_of_ge hb.1.le))
    have hzero : (0 : ℝ) ∈ Icc (s n a) (s n b) := by rw [hsa, hsb]; constructor <;> norm_num
    obtain ⟨z, _, hz⟩ := intermediate_value_Icc (ha.2.le.trans hb.1.le) (hl n).continuous.continuousOn hzero
    have hz' := he n z 1
    rw [hz] at hz'
    simp at hz'
    linarith
