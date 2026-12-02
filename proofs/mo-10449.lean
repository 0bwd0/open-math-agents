import OMAStatements.S_mo_10449

theorem OMA.solution : type_of% @OMA.S_mo_10449.main := by
  classical
  intro A B _ _ _ _ _ _
  have : Finite B := Module.finite_of_finite A
  have : Fintype B := Fintype.ofFinite B
  have hm : (∏ b : B, (Polynomial.X - Polynomial.C b)).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun b _ => Polynomial.monic_X_sub_C b)
  have hd : (∏ b : B, (Polynomial.X - Polynomial.C b)).natDegree = Fintype.card B := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun b _ => Polynomial.monic_X_sub_C b)]
    simp
  have hc : 0 < Fintype.card B := Fintype.card_pos
  refine ⟨∏ b : B, (Polynomial.X - Polynomial.C b) + 1, ?_, ?_⟩
  · exact hm.add_of_left (Polynomial.degree_lt_degree (by simpa [hd] using hc))
  · intro b h
    have : (∏ b' : B, (Polynomial.X - Polynomial.C b')).eval b = 0 :=
      by rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp)
    simp [this] at h
