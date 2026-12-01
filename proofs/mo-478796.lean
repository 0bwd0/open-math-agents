import OMAStatements.S_mo_478796
import Mathlib
open MeasureTheory Set
 theorem OMA.solution : type_of% @OMA.S_mo_478796.main := by
  intro Ω m μ inst K f hK hf _
  have hs : ∀ᵐ y ∂μ, MemLp (fun x => K (x,y)) 2 μ := by
    have hi := (memLp_two_iff_integrable_sq_norm hK.1).mp hK
    filter_upwards [hK.1.prodMk_right, hi.prod_left_ae] with y hm h
    exact (memLp_two_iff_integrable_sq_norm hm).mpr h
  filter_upwards [hs] with y hy
  constructor
  · intro H
    have hg : Integrable (fun x => K (x,y) * f x) μ := hy.integrable_mul hf
    have hz := hg.ae_eq_zero_of_forall_setIntegral_eq_zero (by
      intro s hsm hfin
      have hi : MemLp (s.indicator (fun _ : Ω => (1:ℝ))) 2 μ := memLp_indicator_const 2 hsm 1 (Or.inr hfin.ne)
      have hh := (H _ hi).2
      rw [← integral_indicator hsm]
      convert hh using 1
      congr 1
      funext x
      by_cases hx : x ∈ s <;> simp [hx])
    filter_upwards [hz] with x hx
    exact (mul_eq_zero.mp hx).symm
  · intro hz h _
    have he : (fun x => K (x,y) * f x * h x) =ᵐ[μ] 0 := by
      filter_upwards [hz] with x hx
      rcases hx with hx | hx <;> simp [hx]
    exact ⟨(integrable_congr he).2 (integrable_zero _ _ _), (integral_congr_ae he).trans (by simp)⟩
