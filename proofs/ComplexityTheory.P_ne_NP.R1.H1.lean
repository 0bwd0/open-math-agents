import OMAReductions.R_ComplexityTheory_P_ne_NP_R1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1.H1 := by
  rintro ⟨d, R, L, hR, hlen, hiff, hnotP⟩ hEq
  have hNP : L ∈ ComplexityTheory.NP := by
    refine ⟨Polynomial.X ^ d + Polynomial.C d, R, hR, fun x => ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    rw [hiff]
    constructor
    · rintro ⟨w, hw, hRw⟩
      exact ⟨w, le_of_eq hw, hRw⟩
    · rintro ⟨w, _, hRw⟩
      exact ⟨w, hlen x w hRw, hRw⟩
  rw [← hEq] at hNP
  exact hnotP hNP
