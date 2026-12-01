import OMAStatements.S_mo_278622
import Mathlib

open MeasureTheory OMA.S_mo_278622

private theorem fast_eq {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) : fast K t = K^t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [fast]
    split
    · rename_i ht
      simp [ht]
    · rename_i ht
      rw [ih (t/2) (by omega)]
      split
      · rename_i he
        rw [← pow_add]
        congr 1 <;> omega
      · rename_i ho
        change K^(t/2) * K^(t/2) * K = K^t
        rw [← pow_add, ← pow_succ]
        congr 1 <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_278622.main := by
  intro T M hT hM m hm a b Ω _ μ _ S hmeas hzero hstep
  let K := kernel M a b
  have law (t : ℕ) (ht : t ≤ T) (v : Fin (M+1)) : μ.real {ω | S t ω = v} = (K^t) 0 v := by
    induction t generalizing v with
    | zero =>
      by_cases hv : (0 : Fin (M+1)) = v <;> simp [hzero, hv]
    | succ t ih =>
      let E := fun u : Fin (M+1) => {ω | S t ω = u ∧ S (t+1) ω = v}
      have hp : {ω | S (t+1) ω = v} = ⋃ u ∈ (Finset.univ : Finset (Fin (M+1))), E u := by
        ext ω
        simp [E]
      have hd : (↑(Finset.univ : Finset (Fin (M+1))) : Set _).PairwiseDisjoint E := by
        intro i _ j _ hij
        apply Set.disjoint_left.mpr
        intro ω hi hj
        exact hij (hi.1.symm.trans hj.1)
      have hme (u : Fin (M+1)) : MeasurableSet (E u) :=
        ((hmeas t) (MeasurableSet.singleton u)).inter ((hmeas (t+1)) (MeasurableSet.singleton v))
      rw [hp, measureReal_biUnion_finset hd (fun u _ => hme u), pow_succ, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro u _
      change μ.real {ω | S t ω = u ∧ S (t+1) ω = v} = _
      rw [hstep t (by omega), ih (by omega)]
  rw [fast_eq]
  exact law T le_rfl m
