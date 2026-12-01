import OMAStatements.S_mo_86970
import Mathlib
open OMA.S_mo_86970 MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86970.main) := by
  intro h
  let x : E 2 := ![1,1]
  let y : E 2 := ![1,2]
  have hx : x ∈ orth 2 := by intro i; fin_cases i <;> norm_num [x]
  have hy : y ∈ orth 2 := by intro i; fin_cases i <;> norm_num [y]
  have hc : Convex ℝ (orth 2) := by
    intro u hu v hv a b ha hb hab i
    change 0 < a * u i + b * v i
    rcases eq_or_lt_of_le ha with ha' | ha'
    · have hb' : b = 1 := by linarith
      simpa [← ha', hb'] using hv i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hu i)) (mul_nonneg hb (hv i).le)
  have he := h 2 (by decide) (fun z => z 0) (fun z hz => hz 0) (fun _ _ _ _ => rfl)
    ⟨hc, fun _ _ _ _ _ _ _ _ _ => le_rfl⟩ (contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffOn
    (Measure.dirac x) (Measure.dirac y) inferInstance inferInstance
    (by simp [Measure.dirac_apply, hx])
    (by simp [Measure.dirac_apply, hy])
    (by intro k p hp; simp [moment, x, y, Pi.mul_apply])
  have hxy : y ≠ x := by intro e; have := congrFun e 1; norm_num [x,y] at this
  have eq := congrArg (fun m : Measure (E 2) => m {x}) he
  simpa [Measure.dirac_apply, hxy] using eq
