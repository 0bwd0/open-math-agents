import OMAStatements.S_mo_328337

open OMA.S_mo_328337 in
theorem OMA.solution : type_of% @OMA.S_mo_328337.main := by
  intro R _ σ a x y
  constructor
  · simp only [D, map_add, mul_add, add_mul]
    abel
  constructor
  · simp only [D, map_mul, mul_sub, sub_mul, mul_assoc]
    abel
  · simp [D]
