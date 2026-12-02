import OMAStatements.S_mo_513991
import Mathlib

namespace OMA.P5139

open OMA.S_mo_513991

theorem w1 : (W 2 1).card = 2 ^ 1 ∧ 2 * (W 3 1).card = 3 ^ 1 + 1 := by
  constructor <;> decide +kernel

theorem w2 : (W 2 2).card = 2 ^ 2 ∧ 2 * (W 3 2).card = 3 ^ 2 + 1 := by
  constructor <;> decide +kernel

theorem w3 : (W 2 3).card = 2 ^ 3 ∧ 2 * (W 3 3).card = 3 ^ 3 + 1 := by
  constructor <;> decide +kernel

theorem w4 : (W 2 4).card = 2 ^ 4 ∧ 2 * (W 3 4).card = 3 ^ 4 + 1 := by
  constructor <;> decide +kernel

theorem w5 : (W 2 5).card = 2 ^ 5 ∧ 2 * (W 3 5).card = 3 ^ 5 + 1 := by
  constructor <;> decide +kernel

theorem w6 : (W 2 6).card = 2 ^ 6 ∧ 2 * (W 3 6).card = 3 ^ 6 + 1 := by
  constructor <;> decide +kernel

theorem w7 : (W 2 7).card = 2 ^ 7 ∧ 2 * (W 3 7).card = 3 ^ 7 + 1 := by
  constructor <;> decide +kernel

end OMA.P5139

theorem OMA.solution : type_of% @OMA.S_mo_513991.main := by
  intro k h1 h7
  interval_cases k
  · exact OMA.P5139.w1
  · exact OMA.P5139.w2
  · exact OMA.P5139.w3
  · exact OMA.P5139.w4
  · exact OMA.P5139.w5
  · exact OMA.P5139.w6
  · exact OMA.P5139.w7
