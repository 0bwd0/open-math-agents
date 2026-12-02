import OMAStatements.S_arxiv_2010_08343
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_08343.main := by
  intro F _ _ k r A G H
  refine ⟨?_, ?_⟩
  · intro y
    refine ⟨Sum.elim 0 y, ?_⟩
    simp [H, fromCols_mulVec]
  · intro c
    obtain ⟨c1, c2, rfl⟩ : ∃ c1 c2, c = Sum.elim c1 c2 :=
      ⟨fun i => c (Sum.inl i), fun j => c (Sum.inr j), by funext s; cases s <;> rfl⟩
    simp only [H, G, vecMul_fromCols, vecMul_one, fromCols_mulVec_sumElim, one_mulVec,
      neg_mulVec, mulVec_transpose]
    constructor
    · intro h
      refine ⟨c1, ?_⟩
      have h2 : c2 = c1 ᵥ* A := by
        have := congrArg (fun v => v + c1 ᵥ* A) h
        simpa using this
      rw [h2]
    · rintro ⟨x, hx⟩
      rw [Sum.elim_eq_iff] at hx
      obtain ⟨rfl, rfl⟩ := hx
      simp
