import OMAStatements.S_mo_425679
import Mathlib

open OMA.S_mo_425679 Set Filter Topology

private theorem inside {t : ℝ} (h : 0 ≤ t) (k : t < 1/12) : (p t, q) ∈ deleted := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> norm_num [p] <;> linarith
  · simp [p, Fin.sum_univ_three]; ring
  · intro i; fin_cases i <;> norm_num [q]
  · rw [Fin.sum_univ_three]; change (1:ℝ)/4 + 1/3 + 5/12 = 1; norm_num
  · intro he
    have := congrFun he 0
    norm_num [p,q] at this

theorem OMA.solution : type_of% @OMA.S_mo_425679.main := by
  refine ⟨inside le_rfl (by norm_num), ?_⟩
  intro hc
  have hp : Continuous p := by
    apply continuous_pi
    intro i; fin_cases i <;> simp [p] <;> fun_prop
  have ht : Tendsto (fun t : ℝ => (p t, q)) (𝓝[>] 0) (𝓝[deleted] (p 0, q)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(hp.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    have hu : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1/12 := (gt_mem_nhds (show (0:ℝ) < 1/12 by norm_num)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hu] with t ht hk
    exact inside (le_of_lt ht) hk
  have hb := ((continuous_apply (1 : Fin 3) : Continuous (fun x : V => x 1)).continuousAt.tendsto.comp (hc.tendsto.comp ht))
  have hz : beta (p 0,q) 1 = 0 := by norm_num [beta,kept,p,q,Fin.sum_univ_three]
  rw [hz] at hb
  have small := hb.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))
  have bad : ∀ᶠ t : ℝ in 𝓝[>] 0, False := by
    filter_upwards [small, self_mem_nhdsWithin] with t hs ht
    change 0 < t at ht
    change beta (p t,q) 1 < 1/4 at hs
    have a : (1:ℝ)/3 < 1/3+t := by linarith
    have b : ¬ (5:ℝ)/12 < 1/4-t := by linarith
    norm_num [beta,kept,p,q,Fin.sum_univ_three,a,b] at hs
    change (1/3+t) / (5/12+(1/3+t)+(if (5:ℝ)/12 < 1/4-t then 1/4-t else 0)) < 1/4 at hs
    rw [if_neg b, add_zero, div_lt_iff₀ (by linarith)] at hs
    linarith
  exact bad.exists.elim (fun _ h => h)
