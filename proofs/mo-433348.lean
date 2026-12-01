import OMAStatements.S_mo_433348
import Mathlib

open OMA.S_mo_433348 MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_433348.main := by
  intro X Y ν r J a Q _ _ _ _ hCP hX hr hJ t
  have hx := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hX t
  have hj := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hJ t
  have hr' : Tendsto (fun n => ((r n : ℝ) : ℂ)) atTop (𝓝 ((a : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((NNReal.continuous_coe.tendsto _).comp hr)
  have h := (Complex.continuous_exp.tendsto _).comp (hr'.mul (hj.sub_const 1))
  apply tendsto_nhds_unique hx
  have hEq : (fun n => charFun (X n).toMeasure t) =
      (fun n => Complex.exp ((r n : ℝ) * (charFun (J n).toMeasure t - 1))) := by
    funext n
    exact hCP n t
  rw [hEq]
  exact h
