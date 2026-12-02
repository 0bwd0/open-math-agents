import OMAStatements.S_mo_416694
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416694.main := by
  rintro ⟨H, hcont, h0, h1, hinj⟩
  let f (t : ℝ) := H t 1 - H t 0
  have hf : ContinuousOn f (Set.Icc 0 1) := (hcont 1).sub (hcont 0)
  have ha : f 0 = 1 := by norm_num [f, h0]
  have hb : f 1 = -1 := by norm_num [f, h1]
  have hz : 0 ∈ Set.Icc (f 1) (f 0) := by rw [ha, hb]; constructor <;> norm_num
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf hz
  exact (by decide : (1 : Fin 2) ≠ 0) (hinj t ht (sub_eq_zero.mp he))
