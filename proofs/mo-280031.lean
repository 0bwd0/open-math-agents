import OMAStatements.S_mo_280031

theorem OMA.solution : type_of% @OMA.S_mo_280031.main := by
  intro n hn a
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by simp [u, v]
  have hb (i : Fin n) : |a i| ≤ ∑ j, |a j| := Finset.single_le_sum
    (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)
  have hsum := (abs_nonneg (a u)).trans (hb u)
  by_cases h : a u = 0
  · refine ⟨fun i => if i = u then 1 else 0, ⟨u, by simp⟩, ?_, ?_⟩
    · simp [mul_ite, h]
    · intro i; by_cases hi : i = u <;> simp [hi] <;> omega
  · refine ⟨fun i => (if i = u then a v else 0) - (if i = v then a u else 0),
      ⟨v, by simp [huv.symm, h]⟩, ?_, ?_⟩
    · simp [mul_sub, mul_ite, Finset.sum_sub_distrib, mul_comm]
    · intro i
      by_cases hu : i = u
      · subst i
        simp [huv]
        linarith [hb v]
      · by_cases hv : i = v
        · subst i
          simp [huv.symm]
          linarith [hb u]
        · simp [hu, hv]
          omega
