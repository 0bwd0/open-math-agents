import OMAStatements.S_mo_387043
import Mathlib
open scoped Matrix.Norms.L2Operator
open NormedSpace

theorem OMA.solution : type_of% @OMA.S_mo_387043.main := by
  intro n hn A B hA hB hcontract h t ht
  let r : ℝ := t / 2
  have hBA : Commute (r • B) (t • A) := (h.symm.smul_left r).smul_right t
  have hAB : Commute (t • A) (r • B) := (h.smul_left t).smul_right r
  have hsum : Commute (r • B + t • A) (r • B) :=
    (Commute.refl _).add_left hAB
  have e1 : exp (r • B) * exp (t • A) = exp (r • B + t • A) := by
    rw [exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hBA]
    all_goals simp [NormedSpace.expSeries_radius_eq_top]
  have e2 : exp (r • B + t • A) * exp (r • B) =
      exp ((r • B + t • A) + r • B) := by
    rw [exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hsum]
    all_goals simp [NormedSpace.expSeries_radius_eq_top]
  have hr : r + r = t := by dsimp [r]; ring
  rw [e1, e2, add_comm (r • B) (t • A), add_assoc, ← add_smul, hr, ← smul_add]
  exact hcontract t ht
