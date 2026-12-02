import OMAStatements.S_mo_158638
namespace OMA.S_mo_158638
open MeasureTheory ProbabilityTheory Finset
noncomputable section

private def atCoord {m} (a k : Fin m) (u : ℝ) := if k=a then u else 1
private def factor {n} (i : Fin n) (k : Fin (n+1)) (u : ℝ) :=
  atCoord i.castSucc k u * atCoord i.succ k u
private theorem product {n} (i : Fin n) (x : Obs n) :
    (∏ k, factor i k (x k)) = prod1 i x := by
  simp only [factor, Finset.prod_mul_distrib]
  simp [atCoord,prod1]
private theorem edge_ne {n} (i : Fin n) : i.castSucc ≠ i.succ := by
  intro e; have := congrArg Fin.val e; simp at this

private theorem edge_mem {n} (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    (i : Fin n) : MemLp (prod1 i) 2 (iid n ν) := by
  apply (memLp_two_iff_integrable_sq (by unfold prod1; fun_prop)).2
  have e (x : Obs n) : prod1 i x ^ 2 = ∏ k, (factor i k (x k))^2 := by
    rw [← product, Finset.prod_pow]
  simp_rw [e]
  apply Integrable.fintype_prod_dep (μ := fun _ : Fin (n+1) => ν)
    (f := fun k u => (factor i k u)^2)
  intro k
  by_cases hc : k=i.castSucc <;> by_cases hs : k=i.succ
  · exact False.elim (edge_ne i (hc.symm.trans hs))
  all_goals simp [factor,atCoord, hc, hs, edge_ne, (edge_ne i).symm]
  all_goals exact hν.integrable_sq

private theorem edge_mean {n} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h0 : (∫ u : ℝ, u ∂ν)=0) (i : Fin n) : (∫ x, prod1 i x ∂iid n ν)=0 := by
  simp_rw [← product]
  rw [iid, integral_fintype_prod_eq_prod (factor i)]
  apply Finset.prod_eq_zero (mem_univ i.castSucc)
  simp [factor, atCoord, edge_ne, h0]

private theorem second_same {n} (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : Fin n) (v : ℝ)
    (h2 : (∫ u : ℝ, u^2 ∂ν)=v) : (∫ x, prod1 i x * prod1 i x ∂iid n ν)=v^2 := by
  simp_rw [← product, ← Finset.prod_mul_distrib]
  rw [iid, integral_fintype_prod_eq_prod (fun k (u : ℝ) => factor i k u * factor i k u)]
  have e (k : Fin (n+1)) :
      (∫ u : ℝ, factor i k u * factor i k u ∂ν) =
      (if k=i.castSucc then v else 1)*(if k=i.succ then v else 1) := by
    by_cases hc : k=i.castSucc <;> by_cases hs : k=i.succ
    · exact False.elim (edge_ne i (hc.symm.trans hs))
    all_goals simp [factor,atCoord,hc,hs,edge_ne,(edge_ne i).symm,← sq,h2]
  simp_rw [e]
  rw [Finset.prod_mul_distrib]
  simp [sq]

private theorem second_diff {n} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h0 : (∫ u : ℝ, u ∂ν)=0) (i j : Fin n) (hij : i<j) :
    (∫ x, prod1 i x * prod1 j x ∂iid n ν)=0 := by
  simp_rw [← product, ← Finset.prod_mul_distrib]
  rw [iid, integral_fintype_prod_eq_prod (fun k (u : ℝ) => factor i k u * factor j k u)]
  apply Finset.prod_eq_zero (mem_univ i.castSucc)
  have hc : i.castSucc ≠ j.castSucc := by simpa using hij.ne
  have hs : i.castSucc ≠ j.succ := by
    intro h
    have e := congrArg Fin.val h
    simp at e
    omega
  simp [factor,atCoord,edge_ne,hc,hs,h0]

private theorem gram {n} (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    (h0 : (∫ u : ℝ, u ∂ν)=0) (v : ℝ) (h2 : (∫ u : ℝ, u^2 ∂ν)=v) (i j : Fin n) :
    covariance (prod1 i) (prod1 j) (iid n ν) = if i=j then v^2 else 0 := by
  let : IsProbabilityMeasure (iid n ν) := by unfold iid; infer_instance
  rw [covariance_eq_sub (edge_mem ν hν i) (edge_mem ν hν j), edge_mean ν h0 i,
    zero_mul, sub_zero]
  rcases lt_trichotomy i j with h|rfl|h
  · simpa [h.ne] using second_diff ν h0 i j h
  · simpa using second_same ν i v h2
  · simpa [h.ne',mul_comm] using second_diff ν h0 j i h

private theorem linear_var {n} (hn : 0<n) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) (h0 : (∫ u : ℝ, u ∂ν)=0) (v : ℝ) (hv : 0<v)
    (h2 : (∫ u : ℝ, u^2 ∂ν)=v) :
    variance (fun x : Obs n => cross x / v) (iid n ν) = 1/n := by
  let : IsProbabilityMeasure (iid n ν) := by unfold iid; infer_instance
  simp only [cross, div_eq_mul_inv]
  rw [variance_mul_const, variance_mul_const, variance_fun_sum (edge_mem ν hν)]
  simp [gram ν hν h0 v h2]
  field_simp

private theorem recenter {n} (hn : 0<n) (x : Obs n) :
    num x = cross x - meanNow x * meanLag x := by
  simp only [num, cross, prod1, sub_mul, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold meanNow meanLag
  field_simp
  ring
end
end OMA.S_mo_158638

open OMA.S_mo_158638 in
theorem OMA.solution : type_of% @OMA.S_mo_158638.main := by
  intro n hn ν hprob hν h0 v hv h2
  refine ⟨gram ν hν h0 v h2,linear_var hn ν hν h0 v hv h2,recenter hn,?_⟩
  intro x hd
  rw [recenter hn]
  field_simp
  ring
