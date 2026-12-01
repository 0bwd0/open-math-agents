import OMAStatements.S_mo_454947
import Mathlib
open OMA.S_mo_454947
open scoped ContDiff
private abbrev fieldX (x : ℝ) := x * (x-1) * (x+1)
theorem OMA.solution : type_of% @OMA.S_mo_454947.main := by
  refine ⟨fieldX, (analyticOnNhd_id.mul (analyticOnNhd_id.sub analyticOnNhd_const)).mul (analyticOnNhd_id.add analyticOnNhd_const), ?_⟩
  intro f s hf hn hs hp hall
  have hX : ContDiff ℝ ∞ fieldX := by unfold fieldX; fun_prop
  have hprod : ContDiff ℝ ∞ (fun t => f t * fieldX t) := hf.mul hX
  have hu : ContDiff ℝ ∞ (divX f fieldX) := (contDiff_infty_iff_deriv.mp hprod).2.div hf hn
  have hq : ContDiff ℝ ∞ (fun t => deriv (divX f fieldX) t / s t) := (contDiff_infty_iff_deriv.mp hu).2.div hs (fun t => (hp t).ne')
  have hc : ∀ x y : ℝ, deriv (divX f fieldX) x / s x = deriv (divX f fieldX) y / s y := by
    apply is_const_of_deriv_eq_zero (hq.differentiable (by simp))
    intro x
    exact (div_eq_zero_iff.mp (hall x)).resolve_right (hp x).ne'
  have atRoot (x : ℝ) (hx : fieldX x = 0) : divX f fieldX x = (x-1)*(x+1)+x*(x+1)+x*(x-1) := by
    have hi := hasDerivAt_id x
    have hd := (hi.mul (hi.sub_const 1)).mul (hi.add_const 1)
    have hh := (((hf.differentiable (by simp)).differentiableAt (x := x)).hasDerivAt).mul hd
    unfold divX
    rw [show deriv (fun t => f t * fieldX t) x = _ from hh.deriv]
    change (deriv f x * fieldX x + f x * ((1 * (x-1) + x * 1) * (x+1) + x*(x-1)*1)) / f x = _
    rw [hx]; field_simp [hn x] <;> ring
  have ha := atRoot (-1) (by norm_num [fieldX])
  have hb := atRoot 0 (by norm_num [fieldX])
  have hd := atRoot 1 (by norm_num [fieldX])
  norm_num at ha hb hd
  obtain ⟨p, _, hpa⟩ := exists_deriv_eq_slope (f := divX f fieldX) (a := (-1:ℝ)) (b := 0) (by norm_num) hu.continuous.continuousOn ((hu.differentiable (by simp)).differentiableOn)
  obtain ⟨q, _, hqa⟩ := exists_deriv_eq_slope (f := divX f fieldX) (a := (0:ℝ)) (b := 1) (by norm_num) hu.continuous.continuousOn ((hu.differentiable (by simp)).differentiableOn)
  rw [ha, hb] at hpa
  rw [hb, hd] at hqa
  norm_num at hpa hqa
  have he := hc p q
  rw [hpa, hqa] at he
  have hneg := (div_neg_of_neg_of_pos (by norm_num : (-3:ℝ)<0) (hp p))
  have hpos := (div_pos (by norm_num : (0:ℝ)<3) (hp q))
  linarith
