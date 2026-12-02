import OMAStatements.S_mo_335193
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335193.main := by
  intro V _ _ G _
  ext v w
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, OMA.S_mo_335193.orientedIncidence]
  by_cases hvw : v = w
  · subst hvw
    have hsq : ∀ e : Sym2 V,
        ((if e ∈ G.incidenceSet v then (if v = e.out.1 then (1 : ℤ) else -1) else 0) *
          (if e ∈ G.incidenceSet v then (if v = e.out.1 then (1 : ℤ) else -1) else 0)) =
          if e ∈ G.incidenceSet v then 1 else 0 := by
      intro e
      split_ifs <;> norm_num
    simp only [hsq]
    rw [Finset.sum_boole]
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, if_false,
      sub_zero]
    rw [← SimpleGraph.card_incidenceFinset_eq_degree]
    congr 2
    ext e
    simp [SimpleGraph.incidenceFinset]
  · simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply_ne _ hvw, SimpleGraph.adjMatrix_apply, zero_sub]
    rw [Finset.sum_eq_single (s(v, w))]
    · by_cases hadj : G.Adj v w
      · have hv : s(v, w) ∈ G.incidenceSet v := ⟨hadj, Sym2.mem_mk_left _ _⟩
        have hw : s(v, w) ∈ G.incidenceSet w := ⟨hadj, Sym2.mem_mk_right _ _⟩
        rw [if_pos hv, if_pos hw, if_pos hadj]
        rcases Sym2.mem_iff.mp (Sym2.out_fst_mem (s(v, w))) with h1 | h1
        · rw [if_pos h1.symm, if_neg (by rw [h1]; exact Ne.symm hvw)]
          norm_num
        · rw [if_neg (by rw [h1]; exact hvw), if_pos h1.symm]
          norm_num
      · have hv : s(v, w) ∉ G.incidenceSet v := fun h => hadj h.1
        rw [if_neg hv, if_neg hadj]
        simp
    · intro e _ he
      by_cases h1 : e ∈ G.incidenceSet v
      · by_cases h2 : e ∈ G.incidenceSet w
        · exfalso
          apply he
          have hve : v ∈ e := h1.2
          have hwe : w ∈ e := h2.2
          exact (Sym2.mem_and_mem_iff hvw).mp ⟨hve, hwe⟩
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
