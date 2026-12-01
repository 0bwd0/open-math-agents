import OMAStatements.S_mo_109175
import Mathlib
open OMA.S_mo_109175 Polynomial
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_109175.main := by
  classical
  intro K _ n d hn hd A B hA x
  let M := blockMat (n := n) A B
  let D : Matrix (Idx n d) (Idx n d) K := x • 1 - M
  have kernel (v : Idx n d → K) : D.mulVec v = 0 ↔ M.mulVec v = x • v := by
    simp only [D, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    constructor
    · intro h
      rw [sub_eq_zero.mp h]
    · intro h
      exact sub_eq_zero.mpr h.symm
  change (∃ v, v ≠ 0 ∧ M.mulVec v = x • v) ↔ (bandPoly n A B).eval x = 0
  simp_rw [← kernel]
  rw [Matrix.exists_mulVec_eq_zero_iff]
  suffices D.det = (bandPoly n A B).eval x by rw [this]
  rw [Matrix.det_apply', bandPoly, Polynomial.eval_finsetSum]
  rw [← Finset.sum_subset (Finset.subset_univ (bandPerms n d)) (f := fun s : Equiv.Perm (Idx n d) => ((s.sign : ℤ) : K) * ∏ i, D (s i) i)]
  · apply Finset.sum_congr rfl
    intro s hs
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hb := (Finset.mem_filter.mp hs).2 i
    by_cases h : s i = i
    · simp [h, D, M, blockMat]
    · simp only [h, if_false, D, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero, zero_sub, M, blockMat, Matrix.of_apply]
      split_ifs <;> simp_all <;> omega
  · intro s _ hnot
    simp only [bandPerms, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
    obtain ⟨i, hi⟩ := hnot
    have h1 : (s i).1 ≠ i.1 := by intro e; simp [e] at hi
    have h2 : (s i).1.val + 1 ≠ i.1.val := by omega
    have h3 : i.1.val + 1 ≠ (s i).1.val := by omega
    have h4 : s i ≠ i := fun e => h1 (congrArg Prod.fst e)
    apply mul_eq_zero.mpr
    right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [D, M, blockMat, Matrix.one_apply_ne h4, h1, h2, h3]
