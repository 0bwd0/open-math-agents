import OMAStatements.S_mo_41933
import Mathlib
open OMA.S_mo_41933 Filter Topology
open scoped ContDiff
private theorem vanish (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (hy : ∀ z, dy f z = 0)
    (hl : Tendsto (fun z => ‖z‖ * f z) (Bornology.cobounded ℂ) (𝓝 0)) : f = 0 := by
  funext z
  let v : ℝ → ℂ := fun t => (z.re : ℂ) + (t : ℂ) * Complex.I
  have him (t : ℝ) : (v t).im = t := by simp [v, Complex.mul_im]
  have hre (t : ℝ) : (v t).re = z.re := by simp [v, Complex.mul_re]
  have hd : Differentiable ℝ (fun t => f (v t)) := by
    apply (hf.differentiable (by simp)).comp
    dsimp [v]
    fun_prop
  have hder (t : ℝ) : deriv (fun s => f (v s)) t = 0 := by
    simpa only [dy, hre, him] using hy (v t)
  have heq (t : ℝ) : f (v t) = f z := by
    have H := is_const_of_deriv_eq_zero hd hder t z.im
    simpa [v, Complex.re_add_im] using H
  have ht : Tendsto (fun t => ‖v t‖) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro t
    calc t ≤ |t| := le_abs_self _
         _ = |(v t).im| := by rw [him]
         _ ≤ _ := Complex.abs_im_le_norm _
  have hprod : Tendsto (fun t => ‖v t‖ * f z) atTop (𝓝 0) := by
    simpa only [Function.comp_def, heq] using hl.comp (tendsto_norm_atTop_iff_cobounded.mp ht)
  have hq := hprod.div_atTop ht
  have hc : Tendsto (fun _ : ℝ => f z) atTop (𝓝 0) := by
    apply hq.congr'
    filter_upwards [ht.eventually_gt_atTop 0] with t ht'
    field_simp [ne_of_gt ht']
  exact tendsto_nhds_unique tendsto_const_nhds hc

private theorem ypos {a b c : ℝ} (h : ((a : ℂ) + Complex.I * (b : ℂ)) / 2 = (c : ℂ)) : b = 0 := by
  have H := congrArg Complex.im ((div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).mp h)
  simpa [Complex.add_im, Complex.mul_im] using H
private theorem yneg {a b c : ℝ} (h : ((a : ℂ) - Complex.I * (b : ℂ)) / 2 = (c : ℂ)) : b = 0 := by
  have H := congrArg Complex.im ((div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).mp h)
  simpa [Complex.sub_im, Complex.mul_im] using H

theorem OMA.solution : type_of% @OMA.S_mo_41933.main := by
  intro f g hf hg h₁ h₂ l₁ l₂ _
  exact ⟨vanish f hf (fun z => ypos (h₁ z)) l₁, vanish g hg (fun z => yneg (h₂ z)) l₂⟩
