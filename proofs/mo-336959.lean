import OMAStatements.S_mo_336959
import Mathlib
open Filter OMA.S_mo_336959
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_336959.main := by
  rintro ⟨L,h⟩
  have hs : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_atTop_atTop.mpr (fun b => ⟨b, fun a ha => by omega⟩)
  have hd := ((h.comp hs).sub h).norm
  have hnorm (x : ℕ) : ‖term x‖ = (1 : ℝ) := by
    rw [term, Complex.norm_exp_ofReal_mul_I]
  have hz : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Finset.sum_range_succ, hnorm] using hd
  have he : (1:ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hz
  norm_num at he
