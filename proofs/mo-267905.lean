import OMAStatements.S_mo_267905
-- Credit: @Oceanswave

/-!
For any `a, b, c, d ∈ A`, each vertex of the two-direction cube `{0, a - b, c - d, a + c - b - d}`
is explicitly realized as a difference of two sums in `A + A`:
`0 = (a + a) - (a + a)`, `a - b = (a + c) - (b + c)`, `c - d = (a + c) - (a + d)`, and
`a + c - b - d = (a + c) - (b + d)`.
-/

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_267905.main := by
  intro A a b c d ha hb hc hd x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rw [← sub_self (a + a)]
    exact Finset.sub_mem_sub (Finset.add_mem_add ha ha) (Finset.add_mem_add ha ha)
  · have h : (a + c) - (b + c) = a - b := by ring
    rw [← h]
    exact Finset.sub_mem_sub (Finset.add_mem_add ha hc) (Finset.add_mem_add hb hc)
  · have h : (a + c) - (a + d) = c - d := by ring
    rw [← h]
    exact Finset.sub_mem_sub (Finset.add_mem_add ha hc) (Finset.add_mem_add ha hd)
  · have h : (a + c) - (b + d) = a + c - b - d := by ring
    rw [← h]
    exact Finset.sub_mem_sub (Finset.add_mem_add ha hc) (Finset.add_mem_add hb hd)
