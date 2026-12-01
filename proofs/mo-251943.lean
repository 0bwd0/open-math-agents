import OMAStatements.S_mo_251943
import Mathlib
open OMA.S_mo_251943 MeasureTheory Set
open scoped ContDiff Interval

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251943.main) := by
  rintro ⟨a,b,c,⟨⟨ha,pa⟩,⟨hb,pb⟩,hc,hi⟩,he⟩
  let f := fun x y : ℝ => deriv (fun u => b (u,y,0)) x
  let g := fun x y : ℝ => deriv (fun v => a (x,v,0)) y
  have hf (y : ℝ) : ContDiff ℝ ∞ (fun x : ℝ => b (x,y,0)) := hb.comp (by fun_prop)
  have hg (x : ℝ) : ContDiff ℝ ∞ (fun y : ℝ => a (x,y,0)) := ha.comp (by fun_prop)
  have f0 (y : ℝ) : (∫ x in (0:ℝ)..1, f x y) = 0 := by
    change (∫ x in (0:ℝ)..1, deriv (fun u => b (u,y,0)) x) = 0
    rw [intervalIntegral.integral_deriv_eq_sub]
    · simpa using sub_eq_zero.mpr (pb 0 y 0).1
    · exact fun x hx => (hf y).differentiable (by simp) x
    · exact ((hf y).continuous_deriv (by simp)).intervalIntegrable _ _
  have g0 (x : ℝ) : (∫ y in (0:ℝ)..1, g x y) = 0 := by
    change (∫ y in (0:ℝ)..1, deriv (fun v => a (x,v,0)) y) = 0
    rw [intervalIntegral.integral_deriv_eq_sub]
    · simpa using sub_eq_zero.mpr (pa x 0 0).2.1
    · exact fun y hy => (hg x).differentiable (by simp) y
    · exact ((hg x).continuous_deriv (by simp)).intervalIntegrable _ _
  have f1 (x : ℝ) : (∫ y in (0:ℝ)..1, f x y) = 1 := by
    have eqn (y : ℝ) : f x y = 1 + g x y := by
      have h := (he x y 0).1
      dsimp [f,g]; linarith
    simp_rw [eqn]
    rw [intervalIntegral.integral_add intervalIntegrable_const (((hg x).continuous_deriv (by simp)).intervalIntegrable _ _),g0]
    simp
  have cf : Continuous (Function.uncurry f) := by
    have e : Function.uncurry f = fun p : ℝ × ℝ => fderiv ℝ b (p.1,p.2,0) (1,0,0) := by
      funext p
      exact (((hb.differentiable (by simp) (p.1,p.2,0)).hasFDerivAt).comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 (p.2,(0:ℝ))))).deriv
    rw [e]
    exact ((hb.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
  let s := Ioc (0:ℝ) 1
  have integ : Integrable (Function.uncurry f) ((volume.restrict s).prod (volume.restrict s)) := by
    rw [Measure.prod_restrict]
    have h : IntegrableOn (Function.uncurry f) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) (volume.prod volume) :=
      cf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact h.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have H : (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, f x y) = ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, f x y := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact integral_integral_swap integ
  simp [f0,f1] at H
