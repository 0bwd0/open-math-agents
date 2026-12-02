import OMAStatements.S_mo_16303

theorem OMA.solution : type_of% @OMA.S_mo_16303.main := by
  intro n k a T hT
  rw [← Real.exp_add]
  congr 1
  have hs : ∑ i, ((k i) ^ 2 + (k i + a i) ^ 2) = 2 * ∑ i, (k i + a i / 2) ^ 2 + (∑ i, (a i) ^ 2) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hs]
  field_simp
  ring
