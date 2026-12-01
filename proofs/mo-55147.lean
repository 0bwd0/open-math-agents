import OMAStatements.S_mo_55147
import Mathlib
open OMA.S_mo_55147 Real MeasureTheory
private lemma calcInt (t : ℝ) :
    let D := t^2 + π^2
    (∫ w in (0:ℝ)..1, w * exp (t*w) * sin (π*w)) =
      exp t * π / D - 2*t*π*(exp t+1)/D^2 := by
  let D := t^2 + π^2
  change _ = exp t * π / D - 2*t*π*(exp t+1)/D^2
  let F := fun w : ℝ => w * exp (t*w) * (t*sin (π*w)-π*cos (π*w))/D - exp (t*w)*((t^2-π^2)*sin (π*w)-2*t*π*cos (π*w))/D^2
  have hD : D ≠ 0 := by dsimp [D]; positivity
  have h (w : ℝ) : HasDerivAt F (w * exp (t*w) * sin (π*w)) w := by
    have i := hasDerivAt_id w
    have e := (i.const_mul t).exp
    have s := (i.const_mul π).sin
    have c := (i.const_mul π).cos
    have h1 := ((i.fun_mul e).fun_mul ((s.const_mul t).fun_sub (c.const_mul π))).div_const D
    have h2 := (e.fun_mul ((s.const_mul (t^2-π^2)).fun_sub (c.const_mul (2*t*π)))).div_const (D^2)
    have hh := h1.fun_sub h2
    apply hh.congr_deriv
    simp only [id_eq]
    field_simp [hD]; dsimp [D]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => h w) (by apply Continuous.intervalIntegrable; fun_prop)]
  change F 1 - F 0 = _
  simp [F]
  field_simp [hD]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_55147.main := by
  intro x hx hx1
  let t := log (x/(1-x))
  let D := t^2 + π^2
  change _ = 2/(x*(1-x))*(x/D-2*t/D^2)
  have hy : 0 < 1-x := sub_pos.mpr hx1
  have ht : t = log x - log (1-x) := log_div hx.ne' hy.ne'
  have he : exp t = x/(1-x) := exp_log (div_pos hx hy)
  have h2 : Gamma 2 = 1 := by simpa using Gamma_nat_eq_factorial 1
  have h3 : Gamma 3 = 2 := by simpa using Gamma_nat_eq_factorial 2
  have hfun (w : ℝ) (_hw : w ∈ Set.uIoo (0:ℝ) 1) : betaDensity w (1-w) x * betaDensity 2 1 w = (2/(π*x)) * (w * exp (t*w) * sin (π*w)) := by
    unfold betaDensity
    rw [show w+(1-w) = 1 by ring, show (2:ℝ)+1=3 by norm_num, Gamma_one, h2, h3, Gamma_mul_Gamma_one_sub]
    norm_num only [sub_self, Real.rpow_zero, one_mul, mul_one, div_one, show (2:ℝ)-1=1 by norm_num, Real.rpow_one]
    rw [rpow_def_of_pos hx, rpow_def_of_pos hy, ht]
    have H : exp (log x*(w-1)) * exp (log (1-x)*(1-w-1)) = exp ((log x-log (1-x))*w)/x := by
      rw [← exp_add, show log x*(w-1)+log (1-x)*(1-w-1) = (log x-log (1-x))*w-log x by ring, exp_sub, exp_log hx]
    rw [show 1 / (π / sin (π*w)) = sin (π*w)/π by rw [one_div_div], mul_assoc (sin _ / π), H]
    ring
  rw [intervalIntegral.integral_congr_uIoo hfun, intervalIntegral.integral_const_mul, calcInt, he]
  have hD : D ≠ 0 := by dsimp [D]; positivity
  change 2/(π*x)*(x/(1-x)*π/D-2*t*π*(x/(1-x)+1)/D^2) = _
  field_simp [hD,hx.ne',hy.ne',pi_ne_zero]; ring
