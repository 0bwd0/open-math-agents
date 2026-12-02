import OMAStatements.S_mo_286160

open OMA.S_mo_286160 in
theorem OMA.solution : type_of% @OMA.S_mo_286160.main := by
  intro h hh
  have := abs_lt.mp hh
  unfold clip clipSlope
  by_cases h₁ : h < 0 <;> by_cases h₂ : h = 0 <;> grind
